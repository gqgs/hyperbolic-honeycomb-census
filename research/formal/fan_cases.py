"""Generate gallery suggestions for the already certified 56-face link models.

Each packed row gives, for a target triangle, the first ridge and a decreasing
integer distance. Lean verifies all inequalities against the original facets.
"""

from collections import deque

from generate import CAPSETS, HERE
from audit_geometry import coordinates, faces


def gallery(triangles):
    facets = [set(t) for t in triangles]
    across = []
    for face, members in enumerate(triangles):
        sides = []
        for k in range(3):
            ridge = facets[face] - {members[k]}
            (other,) = [
                j for j, verts in enumerate(facets) if j != face and ridge <= verts
            ]
            sides.append(other)
        across.append(sides)
    first = [[0] * len(facets) for _ in facets]
    depth = [[0] * len(facets) for _ in facets]
    for target, end in enumerate(facets):
        # Reverse BFS only allows shedding a vertex outside the target.
        distance = {target: 0}
        queue = deque([target])
        while queue:
            curr = queue.popleft()
            for previous in across[curr]:
                if previous in distance:
                    continue
                edge = across[previous].index(curr)
                if triangles[previous][edge] in end:
                    continue
                distance[previous] = 1 + distance[curr]
                first[previous][target] = edge
                depth[previous][target] = distance[previous]
                queue.append(previous)
        assert len(distance) == len(facets)
    return across, first, depth


def packed(rows, width):
    assert all(0 <= x < 2**width for row in rows for x in row)
    return (
        "#["
        + ",".join(
            str(sum(x << (width * j) for j, x in enumerate(row))) for row in rows
        )
        + "]"
    )


def emit():
    out = HERE / "FanCases"
    out.mkdir(exist_ok=True)
    for c, caps in enumerate(CAPSETS):
        across, first, depth = gallery(faces(coordinates(caps)))
        body = f"""import LinkData
import FanAdapter
namespace Census.SiteFan
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def model{c} : Data (Fin 56) := fromLink Links.vs{c} Links.fs{c}.toArray
  {packed(across, 6)}
  {packed(first, 2)}
  {packed(depth, 5)}
theorem cert{c} : model{c}.Certificate := by
  constructor <;> decide +kernel
#print axioms cert{c}
end Census.SiteFan
"""
        (out / f"Case{c}.lean").write_text(body)


if __name__ == "__main__":
    emit()
