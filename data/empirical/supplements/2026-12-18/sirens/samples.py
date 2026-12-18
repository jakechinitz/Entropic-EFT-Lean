"""Cache only relevant numerical columns from the official GWTC-6 release."""
from histories import ROOT, Path, np, json
import tarfile, tempfile, urllib.request, hashlib

ARCHIVE=Path(tempfile.gettempdir())/'GWTC6-24369472-results.tar.gz'
CACHE=ROOT/'columns.npz'
prefix='result_GWTC6_20260921_'
names=['icarogw_GR_fp_spectral_Om0','icarogw_wCDM_fp_spectral_Om0',
       'icarogw_wCDM_fp3p_spectral_Om0','icarogw_GR_fp_des_eps1','gwcosmo_GR_fp_des_eps1']
bright='posterior_GW170817_H0_GWTC6.json'
def prepare():
    meta=json.loads((ROOT/'metadata.json').read_text())
    file=next(f for f in meta['files'] if f['key']=='results.tar.gz')
    assert file['links']['self']=='https://zenodo.org/api/records/24369472/files/results.tar.gz/content'
    if not ARCHIVE.exists():
        with urllib.request.urlopen(file['links']['self'],timeout=120) as f, ARCHIVE.open('xb') as out:
            while buf:=f.read(1024*1024): out.write(buf)
    assert ARCHIVE.stat().st_size==file['size']
    with ARCHIVE.open('rb') as inp:
        assert 'md5:'+hashlib.file_digest(inp,'md5').hexdigest()==file['checksum']
    print('Verified',file['size'],file['checksum'],flush=True)
    targets={prefix+k+'.json':k for k in names}
    arrays={}
    with tarfile.open(ARCHIVE,'r|gz') as tf:
        for item in tf:
            key=Path(item.name).name
            if key==bright:
                data=json.load(tf.extractfile(item))
                arrays['bright']=np.column_stack((data['prior'],data['posterior']))
                print('bright',arrays['bright'].shape,flush=True)
            if key not in targets: continue
            name=targets[key]
            data=json.load(tf.extractfile(item))
            vals=data['posterior']['content']
            pars=['H0']
            if 'Om0' in name: pars.append('Om0')
            if 'wCDM' in name:
                print('keys',list(vals)[:30],flush=True)
                pars.append(next(q for q in ['w0','w','w_0'] if q in vals))
            arrays[name]=np.column_stack([vals[q] for q in pars])
            assert np.isfinite(arrays[name]).all()
            print(name,arrays[name].shape,flush=True)
            for q in pars:
                prior=data['priors'][q]
                print(q,prior['__name__'],prior['kwargs']['minimum'],prior['kwargs']['maximum'],flush=True)
                assert prior['__name__']=='Uniform'
                arrays[name+'_'+q]=np.array([prior['kwargs']['minimum'],prior['kwargs']['maximum']])
    assert set(names+['bright'])<=set(arrays)
    with CACHE.open('xb') as f:
        np.savez_compressed(f,**arrays)

if __name__=='__main__' and not CACHE.exists():
    prepare()
