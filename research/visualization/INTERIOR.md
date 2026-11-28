# Census film: interior view (private)

This is a **finite, exact witness patch**, not a complete rendering of an infinite tessellation or a newly established classification theorem. The witness is the same adjacent-two-cap extension A as the exterior studies, recorded in `witnesses.json`.

The renderer builds the 56 exact local cells by edge reflection; their convex supporting facets are certified using the rational hull test in `cyclic_hull_audit.py`. The chart matrices preserve the Lorentz form. The patch contains 139 transported vertex stars, selected from all 841 charts at graph distance at most two by origin-centered cosh distance ≤22. Identical cells and faces are merged by exact rational vertex sets. Every unique displayed edge is checked to satisfy cosh(edge length)=8; every transported vertex has Lorentz norm −1. Faces are the actual planar hyperbolic cell facets, rendered semi-transparently with a color determined by polygon order. When the observer grazes a face plane or geodesic line, a smooth distance-dependent opacity fade removes clipping flashes without modifying the cells. The finite patch and fog intentionally leave the asymptotic distant tiling incomplete.

A periodic Lorentz boost moves the observer around a small closed loop, with a tangent-facing orientation. The perspective is the genuine observer-centered tangent projection: for Lorentz-transformed v=(x,y,z,w), screen coordinates are proportional to (x/z,y/z), clipped at positive Klein z. Thus hyperbolic geodesic segments are perspective lines. Camera movement does not deform the underlying geometry. No content outside the finite chart patch is synthesized. This is a 12-second private visual study.

## Reproduce

From the film directory, with `../coxeter-audit-checkpoint` containing the research modules and a Mesa/OpenGL+EGL environment:

```sh
OPENBLAS_NUM_THREADS=1 python interior_preview.py --size 1080 --fps 60 --seconds 12
```

A cache of exact-verified geometry is regenerated from the source when missing. The render uses an owned EGL pbuffer with automatic cleanup (no browser). FFmpeg encodes the output as H.264, tagged BT.709 SDR. The terminal pose is compared byte-for-byte to the first raw frame. Run `python interior_verify.py` to decode all 720 frames, check the seam and produce a contact sheet.

