module

public import DCH.Hull.ChartSlotWireHeaderSetup
import Mathlib.Tactic

/-! Directory initialization writes the two incoming links only on the headers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Reset
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

private theorem directory_empty (m : Memory) {left right : ℕ}
    (lreg : m.regs 7=.ptr left) (rreg : m.regs 9=.ptr right)
    (aliveL' : left∈m.heap.keys) (aliveR' : right∈m.heap.keys) :
    ∃ n, (Fragment.straight dirOps).Runs m n 10 (m.heap.keys.card+1) ∧
      n.regs 9=.ptr m.fresh ∧ FingerTree.Code.read n.heap m.fresh 2=some .nil := by
  let h := m.heap.insert m.fresh (dirRow left right)
  let g := setField h left 2 (.ptr m.fresh)
  let k := setField g right 2 (.ptr m.fresh)
  have ex : Extends m.heap h := Extends.insert _ _ _ m.fresh_absent
  have aliveL : left∈h.keys := ex.keys aliveL'
  have aliveR : right∈g.keys := by simpa [g,set_keys] using ex.keys aliveR'
  let s : Memory := ⟨Function.update (Function.update m.regs 8 (.ptr right)) 9 (.ptr m.fresh),h⟩
  have start : runOps m [.copy 9 8,.allocate 9,.put ⟨9,3,7⟩,.put ⟨9,4,8⟩]=some s := by
    simp [runOps,Op.apply,change,dirRow,s,h,lreg,rreg,Function.update,Memory.fresh]
  let t : Memory := {s with heap:=g}
  let u : Memory := {t with heap:=k}
  have dptr : s.regs 9=.ptr m.fresh := by simp [s]
  have putL : (Op.put ⟨7,2,9⟩).apply s=some t := by
    simpa [t,g,dptr] using doWrite (field:=2) (src:=9) s (show s.regs 7=.ptr left by simpa [s,Function.update] using lreg) aliveL
  have e : t.regs 9=.ptr m.fresh := dptr
  have putR : (Op.put ⟨8,2,9⟩).apply t=some u := by
    simpa [u,k,e] using doWrite (field:=2) (src:=9) t (show t.regs 8=.ptr right by simp [t,s,Function.update]) aliveR
  obtain ⟨p,hp⟩ := Finmap.mem_iff.mp (show left∈k.keys by simpa [k,g,set_keys] using aliveL)
  obtain ⟨q,hq⟩ := Finmap.mem_iff.mp (show right∈k.keys by simpa [k,set_keys] using aliveR)
  let v := u.set 0 (p 1)
  let n := (v.set 1 (q 1)).set 2 .nil
  have loadL : (Op.read 7 1 0).apply u=some v := doRead u (by simpa [u,t,s,Function.update] using lreg)
    (by change FingerTree.Code.read k left 1=some (p 1);simp [FingerTree.Code.read,hp])
  have loadR : (Op.read 8 1 1).apply v=some (v.set 1 (q 1)) := doRead (addr:=right) v (by simp [v,u,t,s,Memory.set,Function.update])
    (by change FingerTree.Code.read k right 1=some (q 1);simp [FingerTree.Code.read,hq])
  have full : runOps m dirOps=some n := by
    change runOps m ([.copy 9 8,.allocate 9,.put ⟨9,3,7⟩,.put ⟨9,4,8⟩]++
      [.put ⟨7,2,9⟩,.put ⟨8,2,9⟩,.read 7 1 0,.read 8 1 1,.clear 2])=_
    rw [run_append,start]
    simp [runOps,putL,putR,loadL,loadR,show (Op.clear 2).apply (v.set 1 (q 1))=some n from rfl]
  refine ⟨n,by simpa [dirOps,Op.allocations] using Fragment.straight_run full,?_,?_⟩
  · simp [n,v,u,t,s,Memory.set,Function.update]
  change FingerTree.Code.read k m.fresh 2=_
  have awayL : m.fresh≠left := fun e => m.fresh_absent (e ▸ aliveL')
  have awayR : m.fresh≠right := fun e => m.fresh_absent (e ▸ aliveR')
  rw [show k=setField g right 2 (.ptr m.fresh) from rfl,
    read_set_other _ _ _ _ _ _ (.inl awayR),
    show g=setField h left 2 (.ptr m.fresh) from rfl,
    read_set_other _ _ _ _ _ _ (.inl awayL)]
  simp [h,FingerTree.Code.read,dirRow,Function.update]

theorem setup_directory (m : Memory) (A B : List Cell) (l : m.regs 0=head A) (r : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) :
    ∃ dir n, setup.Runs m n (7*(A.length+B.length)+41) (m.heap.keys.card+3) ∧
      n.regs 9=.ptr dir ∧ FingerTree.Code.read n.heap dir 2=some .nil := by
  let v := m.set 6 (head B)
  have entry_ : saveRight.Runs m v 2 m.heap.keys.card := by
    have go := Fragment.straight_run (ops:=[.copy 1 6]) (m:=m) (n:=v) (by simp [runOps,Op.apply,r,v,Memory.set])
    simpa [saveRight,Op.allocations] using go
  have vx : v.regs 0=head A := by simpa [v,Memory.set,Function.update] using l
  obtain ⟨lh,z,zrun,zsrc,zreg,_,_,zsz,⟨h,hf,hz,fresh⟩,save⟩ := SourceHeader.run false A v a vx
  have z6 : z.regs 6=head B := (save 6 (by decide) (by decide)).trans (by simp [v,Memory.set])
  let t := (z.set 7 (.ptr lh)).set 0 (head B)
  have next : switchSide.Runs z t 3 z.heap.keys.card := by
    have go := Fragment.straight_run (ops:=[.copy 9 7,.copy 6 0]) (m:=z) (n:=t) (by simp [runOps,Op.apply,zreg,z6,t,Memory.set,Function.update])
    simpa [switchSide,Op.allocations] using go
  have ex := Extends.insert h lh (SourceHeader.headerRow A) fresh
  have bz : Chain z.heap 1 B := hz ▸ ex.chain (hf.chain (by decide) b)
  have tr : t.regs 0=head B := by simp [t,Memory.set]
  obtain ⟨rh,u,urun,usrc,ureg,_,_,usz,⟨k,kf,hu,rfresh⟩,keep⟩ := SourceHeader.run true B t bz tr
  have zk : z.heap.keys=insert lh m.heap.keys := by simp [hz,insertKeys,hf.keys,v,Memory.set]
  have uk : u.heap.keys=insert rh z.heap.keys := by simp [hu,insertKeys,kf.keys,t,Memory.set]
  have lr : u.regs 7=.ptr lh := (keep 7 (by decide) (by decide)).trans (by simp [t,Memory.set,Function.update])
  obtain ⟨n,final,reg,ok⟩ := directory_empty u lr ureg
    (by simp [uk,zk]) (by simp [uk])
  have whole := Fragment.join (Fragment.join (Fragment.join (Fragment.join entry_ (show (header false).Runs v z _ _ from zrun)) next)
    (show (header true).Runs t u _ _ from urun)) final
  have sv : v.heap=m.heap := rfl
  have st : t.heap=z.heap := rfl
  exact ⟨_,n,whole.weaken (by omega) (by simp [sv,st] at *;omega),reg,ok⟩

end DCH.Merger.Physical.SharedHandle.Creation.Reset
