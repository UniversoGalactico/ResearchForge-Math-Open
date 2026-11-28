"""Run historical mathematical tests in their own unchanged engine root."""
import subprocess, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]/'researchforge_math'/'_engine'
for n in (279,280,281):
    subprocess.run([sys.executable,'-B','-m','unittest','discover','-s',f'tests/m{n}','-v'],cwd=ROOT,check=True,timeout=180)
