# Poincaré visual study (private)
 
- Witness A from `witnesses.json`, adjacent-two-cap link `(18,6,1,4,1)`.
- Finite patch: all complete cells incident on the root and its 30 neighbors, 1,498 distinct whole cells, 12,490 distinct supporting faces (2,816 triangles, 3,414 squares, 6,260 hexagons), 25,032 unique edges. All charts use rational exact arithmetic with Lorentz form `7(x²+y²+z²)-w²`. Supporting facet proposals are checked in exact rational Klein coordinates; every boundary edge satisfies cosh(length) = 8 and every model cell passes checks of face inventories and Euler characteristic.
- Render: orthographic 3D Poincaré projection `v/(w+1)` of the isometrically transformed physical unit hyperboloid. Arc samples interpolate by intrinsic arclength. Faces use the actual ordered geodesic boundaries with an artistic depth-sorted tint, not physically exact transparent optics. The modest hyperbolic camera boost varies sinusoidally while the 3D projected ball revolves.
- In the sampled boosts 0, .23, .46, the maximum Poincaré radius was < 1 and numerical Minkowski sample error was < 3.5e-10. Maximum 17-point edge chord mid-segment deviation at 1080 was 0.34 px; deliberately decimating peripheral edges gives a worst sampled error 1.03 px. 1.5× internal supersampling and Lanczos resolve. The first and mathematical endpoint frames were byte-identical after rendering. Actual encoded last frame precedes endpoint by 1/60 sec.
- This finite chart patch is a visualization of the computationally certified candidate, not an independent theorem of global realizability, novelty or the full classification.

## Reproduce
Run alongside the existing private research checkout (the script resolves `../coxeter-audit-checkpoint`), with Python, NumPy, SciPy, Pillow, SymPy and FFmpeg installed:

```bash
OPENBLAS_NUM_THREADS=1 python poincare_preview.py --still --size 1080
OPENBLAS_NUM_THREADS=1 python poincare_preview.py --size 1080 --seconds 12 --fps 60 --workers 2
```

The generated geometry cache `poincare_geometry.npz` is optional (remove it for fresh exact enumeration). It and rendered MP4/PNGs are generated assets, not sources to commit.

## Preview QA

`Census - Poincare - witness A - preview.mp4`: H.264 SDR, 1080×1080, 60fps, 720 frames, exactly 12 seconds. Full FFmpeg decode succeeded. The decoded frames 0, 180, 360, 540 and 719 were visually checked for framing, legibility and overdraw. At half-resolution, the mean channel differences for adjacent frame pairs (0,1), (718,719), and wrap (719,0) were respectively 6.23, 6.26, 6.53 of 255.

SHA-256: `beb7f74daa6f67342bc239d79034dd11e6fe263bd4a0b51632c5c53b7ffc373a`.

