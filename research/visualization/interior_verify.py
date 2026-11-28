"""Decode the private interior MP4 and verify the expected 720 frames and seam."""
import json, subprocess, hashlib
from pathlib import Path
from PIL import Image
from interior_preview import camera
import numpy as np
R=Path(__file__).parent
p=R/'Census - Interior - preview.mp4'
meta=json.loads(subprocess.check_output(['ffprobe','-v','error','-show_streams','-of','json',str(p)]))['streams'][0]
assert meta['width']==1080 and meta['height']==1080 and meta['r_frame_rate']=='60/1'
assert meta['color_space']=='bt709' and meta['color_transfer']=='bt709' and meta['color_primaries']=='bt709'
raw=subprocess.check_output(['ffmpeg','-v','error','-threads','2','-i',str(p),'-vf','scale=240:240:flags=area','-f','rawvideo','-pix_fmt','rgb24','-threads','1','-'])
f=np.frombuffer(raw,np.uint8).reshape(-1,240,240,3)
assert len(f)==720
assert np.min(np.std(f.astype(float),axis=(1,2,3)))>8
seam=float(np.mean(np.abs(f[0].astype(float)-f[-1])))
adj=np.mean(np.abs(f[1:].astype(float)-f[:-1]),axis=(1,2,3))
assert seam<=max(adj[:30].max(),adj[-30:].max())*1.1
assert adj.max()<1.7*np.median(adj), 'unexpected abrupt flash'
sheet=Image.new('RGB',(720,480))
for i,n in enumerate([0,120,240,360,480,600]):
    sheet.paste(Image.fromarray(f[n]),((i%3)*240,(i//3)*240))
sheet.save(R/'interior-contact.jpg',quality=95)
stats=json.loads((R/'interior-verification.json').read_text())
J=np.diag([1,1,1,-1]); camera_lorentz_residual=max(float(np.max(np.abs(camera(t).T@J@camera(t)-J))) for t in np.linspace(0,1,1001))
assert camera_lorentz_residual<1e-13 and np.array_equal(camera(0),camera(1))
stats.update(camera_lorentz_residual=camera_lorentz_residual,decoded_frame_count=len(f),codec=meta['codec_name'],pixel_format=meta['pix_fmt'],color_space=meta['color_space'],
   seam_mean_abs_240px=seam,median_adjacent_mean_abs_240px=float(np.median(adj)),
   max_near_seam_adjacent_mean_abs_240px=float(max(adj[:30].max(),adj[-30:].max())),
   max_adjacent_mean_abs_240px=float(adj.max()),
   sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)
(R/'interior-verification.json').write_text(json.dumps(stats,indent=2))
print(json.dumps(stats,indent=2))

