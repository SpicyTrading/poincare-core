set -e
cd /home/user/mb
rm -rf trim2 min2 merged2
python3 trim.py /tmp/closure_top5.json /home/user/mb/trim2
MB_FREEZE=/home/user/mb/namemap.frozen.json MB_TRIM=/home/user/mb/trim2 MB_MIN=/home/user/mb/min2 python3 minify_all.py
PYTHONHASHSEED=0 MB_MIN=/home/user/mb/min2 MB_OUT=/home/user/mb/merged2 python3 merge.py
