set -e
cd /home/user/mb
python3 trim.py /tmp/closure_top5.json /home/user/mb/trim
python3 minify_all.py
python3 merge.py
cp -r merged merged.orig
mkdir -p build
nice python3 build.py /home/user/mb/merged /home/user/mb/build 4
