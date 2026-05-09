import pygame
import collections
import math
import json
import heapq
import copy
from tkinter import messagebox, Tk, simpledialog

root = Tk()
root.withdraw()

class Graph:    
    def __init__(self):
        self.adj_list = {} 
        self.nodes_pos = {}
        self.edge_weights = {} 

    def add_node(self, node_id, pos):
        if node_id not in self.adj_list:
            self.adj_list[node_id] = []
            self.nodes_pos[node_id] = pos

    def add_edge(self, u, v, weight=1):
        if u in self.adj_list and v in self.adj_list:
            if v not in self.adj_list[u]:
                self.adj_list[u].append(v)
                self.adj_list[v].append(u)
            edge = tuple(sorted((u, v)))
            self.edge_weights[edge] = weight

    def get_edge_list(self):
        edges = []
        seen = set()
        for u in self.adj_list:
            for v in self.adj_list[u]:
                edge = tuple(sorted((u, v)))
                if edge not in seen:
                    w = self.edge_weights.get(edge, 1)
                    edges.append((u, v, w))
                    seen.add(edge)
        return edges

    def get_adjacency_matrix(self):
        n = len(self.adj_list)
        if n == 0: return []
        matrix = [[0] * n for _ in range(n)]
        nodes = sorted(list(self.adj_list.keys()))
        node_to_idx = {node: i for i, node in enumerate(nodes)}
        for (u, v) in self.edge_weights.keys():
            if u in node_to_idx and v in node_to_idx:
                i, j = node_to_idx[u], node_to_idx[v]
                matrix[i][j] = 1
                matrix[j][i] = 1
        return matrix

    def save_to_file(self, filename="graph_data.json"):
        serializable_weights = {f"{u}-{v}": w for (u, v), w in self.edge_weights.items()}
        data = {
            "adj_list": self.adj_list,
            "nodes_pos": self.nodes_pos,
            "edge_weights": serializable_weights
        }
        with open(filename, "w") as f:
            json.dump(data, f)

    def load_from_file(self, filename="graph_data.json"):
        try:
            with open(filename, "r") as f:
                data = json.load(f)
            self.adj_list = {int(k): v for k, v in data["adj_list"].items()}
            self.nodes_pos = {int(k): v for k, v in data["nodes_pos"].items()}
            self.edge_weights = {}
            for k, w in data["edge_weights"].items():
                u, v = map(int, k.split("-"))
                self.edge_weights[(u, v)] = w
            return max(self.adj_list.keys()) + 1 if self.adj_list else 0
        except FileNotFoundError:
            return None

    def bfs_step(self, start):
        if start not in self.adj_list: return
        visited, queue = {start}, collections.deque([start])
        while queue:
            u = queue.popleft()
            yield u
            for v in sorted(self.adj_list[u]):
                if v not in visited:
                    visited.add(v); queue.append(v)

    def dfs_step(self, start):
        if start not in self.adj_list: return
        visited, stack = set(), [start]
        while stack:
            u = stack.pop()
            if u not in visited:
                visited.add(u); yield u
                for v in sorted(self.adj_list[u], reverse=True):
                    if v not in visited: stack.append(v)

    def find_shortest_path(self, start, end):
        if start not in self.adj_list or end not in self.adj_list: return []
        distances = {node: float('inf') for node in self.adj_list}
        previous_nodes = {node: None for node in self.adj_list}
        distances[start] = 0
        pq = [(0, start)]
        while pq:
            current_dist, u = heapq.heappop(pq)
            if u == end: break
            if current_dist > distances[u]: continue
            for v in self.adj_list[u]:
                weight = self.edge_weights.get(tuple(sorted((u, v))), 1)
                distance = current_dist + weight
                if distance < distances[v]:
                    distances[v] = distance
                    previous_nodes[v] = u
                    heapq.heappush(pq, (distance, v))
        path = []
        curr = end
        while curr is not None:
            path.append(curr)
            curr = previous_nodes[curr]
        path = path[::-1]
        return path if path and path[0] == start else []

    def check_bipartite(self):
        colors = {}
        for node in self.adj_list:
            if node not in colors:
                queue, colors[node] = collections.deque([node]), 0
                while queue:
                    u = queue.popleft()
                    for v in self.adj_list[u]:
                        if v not in colors:
                            colors[v] = 1 - colors[u]; queue.append(v)
                        elif colors[v] == colors[u]: return False, {}
        return True, colors

    def kruskal(self):
        edges = [(w, u, v) for (u, v), w in self.edge_weights.items()]
        edges.sort()
        parent = {n: n for n in self.adj_list}
        def find(i):
            if parent[i] == i: return i
            return find(parent[i])
        mst = []
        for w, u, v in edges:
            root_u, root_v = find(u), find(v)
            if root_u != root_v:
                mst.append(tuple(sorted((u, v))))
                parent[root_u] = root_v
        return mst

    def prim(self):
        if not self.adj_list: return []
        start = list(self.adj_list.keys())[0]
        visited, mst = {start}, []
        while len(visited) < len(self.adj_list):
            edges = []
            for u in visited:
                for v in self.adj_list[u]:
                    if v not in visited:
                        w = self.edge_weights.get(tuple(sorted((u, v))), 1)
                        edges.append((w, u, v))
            if not edges: break
            w, u, v = min(edges)
            mst.append(tuple(sorted((u, v)))); visited.add(v)
        return mst

    def ford_fulkerson(self, source, sink):
        res_cap = {}
        for (u, v), w in self.edge_weights.items():
            res_cap[(u, v)] = w
            res_cap[(v, u)] = 0
        flow = 0
        while True:
            parent = {source: None}
            queue = collections.deque([(source, float('inf'))])
            path_flow, found = 0, False
            while queue:
                u, f = queue.popleft()
                for v in self.adj_list[u]:
                    cap = res_cap.get((u, v), 0)
                    if v not in parent and cap > 0:
                        parent[v] = u
                        new_f = min(f, cap)
                        if v == sink:
                            path_flow, found = new_f, True
                            break
                        queue.append((v, new_f))
                if found: break
            if not found: break
            flow += path_flow
            curr = sink
            while curr != source:
                prev = parent[curr]
                res_cap[(prev, curr)] -= path_flow
                res_cap[(curr, prev)] += path_flow
                curr = prev
        return flow
    
    def get_euler_start_node(self):
        odd_nodes = [n for n in self.adj_list if len(self.adj_list[n]) % 2 != 0]
        if len(odd_nodes) == 0:
            return list(self.adj_list.keys())[0] if self.adj_list else None
        elif len(odd_nodes) == 2:
            return odd_nodes[0]
        return None

    def fleury(self):
        start_node = self.get_euler_start_node()
        if start_node is None: return []
        
        temp_adj = copy.deepcopy(self.adj_list)
        path = []
        u = start_node
        
        def is_bridge(u, v, adj):
            if len(adj[u]) == 1: return False
            
            count1 = self._dfs_count(u, adj)
            adj[u].remove(v)
            adj[v].remove(u)
            count2 = self._dfs_count(u, adj)
            adj[u].append(v)
            adj[v].append(u)
            return count1 > count2

        while len(temp_adj[u]) > 0:
            path.append(u)
            chosen_v = temp_adj[u][0]
            for v in temp_adj[u]:
                if not is_bridge(u, v, temp_adj):
                    chosen_v = v
                    break
            temp_adj[u].remove(chosen_v)
            temp_adj[chosen_v].remove(u)
            u = chosen_v
        path.append(u)
        return path

    def _dfs_count(self, u, adj):
        visited = {u}
        stack = [u]
        count = 1
        while stack:
            curr = stack.pop()
            for v in adj[curr]:
                if v not in visited:
                    visited.add(v)
                    stack.append(v)
                    count += 1
        return count

    def hierholzer(self):
        start_node = self.get_euler_start_node()
        if start_node is None: return []
        
        temp_adj = copy.deepcopy(self.adj_list)
        stack = [start_node]
        path = []
        
        while stack:
            u = stack[-1]
            if temp_adj[u]:
                v = temp_adj[u].pop()
                temp_adj[v].remove(u)
                stack.append(v)
            else:
                path.append(stack.pop())
        return path[::-1]

def run_app():
    pygame.init()
    screen = pygame.display.set_mode((1150, 850))
    pygame.display.set_caption("GRAPH VISUALIZER PRO - EULER EDITION")
    font = pygame.font.SysFont("Arial", 14, bold=True)
    matrix_font = pygame.font.SysFont("Courier New", 13, bold=True)
    
    g = Graph()
    nodes_cnt, sel_node = 0, None
    res_nodes, res_edges = [], []
    current_mode, current_step_gen = "NORMAL", None
    bi_colors = {}

    while True:
        screen.fill((255, 255, 255))
        
        pygame.draw.rect(screen, (245, 245, 245), (800, 50, 330, 230))
        screen.blit(font.render("ADJACENCY LIST:", True, (0, 0, 200)), (810, 60))
        for i, (node, neighbors) in enumerate(list(g.adj_list.items())[:8]):
            screen.blit(font.render(f"Node {node}: {neighbors}", True, (60, 60, 60)), (810, 85 + i*22))

        pygame.draw.rect(screen, (245, 245, 245), (800, 300, 330, 230))
        screen.blit(font.render("EDGE LIST (Weight):", True, (0, 0, 200)), (810, 310))
        for i, (u, v, w) in enumerate(g.get_edge_list()[:8]):
            screen.blit(font.render(f"({u}-{v}) : {w}", True, (60, 60, 60)), (810, 335 + i*22))

        pygame.draw.rect(screen, (235, 245, 235), (800, 550, 330, 270))
        screen.blit(font.render("ADJACENCY MATRIX:", True, (0, 100, 0)), (810, 560))
        
        if nodes_cnt > 0:
            adj_matrix = g.get_adjacency_matrix()
            if adj_matrix:
                header = "    " + " ".join([f"{i}" for i in range(len(adj_matrix))])
                screen.blit(matrix_font.render(header[:40], True, (150, 0, 0)), (815, 585))
                for i, row in enumerate(adj_matrix[:12]):
                    row_str = f"{i} | " + " ".join(map(str, row))
                    screen.blit(matrix_font.render(row_str[:40], True, (30, 30, 30)), (815, 605 + i*18))

        status_txt = f"MODE: {current_mode} | Nodes: {len(g.adj_list)} | Selected: {sel_node}"
        screen.blit(font.render(status_txt, True, (200, 0, 0)), (10, 10))
        guide = [
            "L-Click: Add Node | R-Click: Select/Connect",
            "B: BFS | D: DFS | SPACE: Next Step | S: Dijkstra (0->Target)",
            "K: Kruskal | P: Prim | T: Bipartite | F: MaxFlow",
            "E: Fleury (Euler) | H: Hierholzer (Euler)",
            "L: SAVE | O: LOAD | R: Reset | N: Normal"
        ]
        for i, t in enumerate(guide): screen.blit(font.render(t, True, (50,50,50)), (10, 35 + i*20))

        for ev in pygame.event.get():
            if ev.type == pygame.QUIT:
                pygame.quit(); return
            if ev.type == pygame.MOUSEBUTTONDOWN:
                if ev.button == 1:
                    g.add_node(nodes_cnt, ev.pos); nodes_cnt += 1
                if ev.button == 3:
                    for nid, npos in g.nodes_pos.items():
                        if math.hypot(npos[0]-ev.pos[0], npos[1]-ev.pos[1]) < 20:
                            if sel_node is None: sel_node = nid
                            else:
                                if sel_node != nid:
                                    w = simpledialog.askinteger("Weight", "Enter weight:", initialvalue=1, minvalue=1)
                                    if w is not None: g.add_edge(sel_node, nid, w)
                                sel_node = None
            if ev.type == pygame.KEYDOWN:
                if ev.key == pygame.K_l:
                    g.save_to_file(); messagebox.showinfo("Saved", "Graph saved to graph_data.json")
                if ev.key == pygame.K_o:
                    cnt = g.load_from_file()
                    if cnt is not None: nodes_cnt = cnt
                if ev.key == pygame.K_r:
                    g = Graph(); nodes_cnt, sel_node, res_nodes, res_edges = 0, None, [], []
                    current_mode, bi_colors, current_step_gen = "NORMAL", {}, None
                if ev.key == pygame.K_n:
                    current_mode, res_nodes, res_edges, bi_colors = "NORMAL", [], [], {}; current_step_gen = None
                if ev.key == pygame.K_b:
                    current_mode, res_nodes = "BFS", []; current_step_gen = g.bfs_step(0)
                if ev.key == pygame.K_d:
                    current_mode, res_nodes = "DFS", []; current_step_gen = g.dfs_step(0)
                if ev.key == pygame.K_SPACE and current_step_gen:
                    try: res_nodes.append(next(current_step_gen))
                    except StopIteration: current_step_gen = None
                if ev.key == pygame.K_s and sel_node is not None:
                    path = g.find_shortest_path(0, sel_node)
                    if path: current_mode, res_nodes = "DIJKSTRA", path
                if ev.key == pygame.K_k:
                    res_edges = g.kruskal(); current_mode = "MST (KRUSKAL)"
                if ev.key == pygame.K_p:
                    res_edges = g.prim(); current_mode = "MST (PRIM)"
                if ev.key == pygame.K_t:
                    is_bi, colors = g.check_bipartite()
                    if is_bi: current_mode, bi_colors = "BIPARTITE", colors
                if ev.key == pygame.K_f and sel_node is not None:
                    flow = g.ford_fulkerson(0, sel_node)
                    messagebox.showinfo("Max Flow", f"Flow 0 -> {sel_node}: {flow}")
                
                # Nút cho Fleury và Hierholzer
                if ev.key == pygame.K_e:
                    path = g.fleury()
                    if path:
                        current_mode, res_nodes = "FLEURY (EULER)", path
                        messagebox.showinfo("Euler Path", f"Fleury: {' -> '.join(map(str, path))}")
                    else:
                        messagebox.showwarning("Euler Path", "No Euler path/circuit exists!")
                
                if ev.key == pygame.K_h:
                    path = g.hierholzer()
                    if path:
                        current_mode, res_nodes = "HIERHOLZER (EULER)", path
                        messagebox.showinfo("Euler Path", f"Hierholzer: {' -> '.join(map(str, path))}")
                    else:
                        messagebox.showwarning("Euler Path", "No Euler path/circuit exists!")

        # Vẽ các cạnh
        for u, v, w in g.get_edge_list():
            color, width = (210, 210, 210), 1
            
            if current_mode in ["DIJKSTRA", "FLEURY (EULER)", "HIERHOLZER (EULER)"] and u in res_nodes and v in res_nodes:
                
                found_edge = False
                for i in range(len(res_nodes)-1):
                    if tuple(sorted((res_nodes[i], res_nodes[i+1]))) == tuple(sorted((u, v))):
                        found_edge = True; break
                if found_edge: 
                    color, width = (255, 0, 0) if "EULER" not in current_mode else (0, 0, 255), 4
            
            elif current_mode.startswith("MST") and tuple(sorted((u, v))) in res_edges:
                color, width = (0, 150, 0), 4
                
            pygame.draw.line(screen, color, g.nodes_pos[u], g.nodes_pos[v], width)
            mx, my = (g.nodes_pos[u][0]+g.nodes_pos[v][0])//2, (g.nodes_pos[u][1]+g.nodes_pos[v][1])//2
            pygame.draw.circle(screen, (255,255,255), (mx, my), 9)
            txt = font.render(str(w), True, (0, 100, 0))
            screen.blit(txt, (mx-txt.get_width()//2, my-txt.get_height()//2))
        
        # Vẽ các nút
        for nid, npos in g.nodes_pos.items():
            color = (120, 120, 120)
            if current_mode == "BIPARTITE" and nid in bi_colors:
                color = (0, 200, 0) if bi_colors[nid] == 0 else (0, 0, 255)
            elif nid in res_nodes:
                if "EULER" in current_mode: color = (0, 0, 200)
                else: color = (255, 0, 0) if current_mode == "DIJKSTRA" else (255, 140, 0)
            if nid == sel_node: color = (0, 0, 0)
            pygame.draw.circle(screen, color, npos, 18)
            label = font.render(str(nid), True, (255, 255, 255))
            screen.blit(label, (npos[0]-label.get_width()//2, npos[1]-label.get_height()//2))

        pygame.display.flip()

if __name__ == "__main__":
    run_app()