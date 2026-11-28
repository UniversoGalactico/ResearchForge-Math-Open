"""Launch optional local GUI from the extracted source."""
import sys
if sys.version_info < (3,11):
    print('Se requiere Python 3.11 o superior / Python 3.11 or later is required.')
    raise SystemExit(2)
from researchforge_math.studio import main
raise SystemExit(main())
