module

public import DCH.Incremental.LocateCut
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Execute an entire upper-chain cut on its live heap. Endpoint search
produces the handles and interval. The erase loop releases the old
vertices' index rows. Three bounded publications install the new links. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine RBTree RBNode Columns.TreeMachine Merger.Physical.BridgeCode WindowSearchMachine
open scoped Classical

def removeInterval : Routine 26 4 := .seq 0 (bounds.code 0) (.seq 0 (WindowErase.clearWindow.bank 6)
  ((assign (.copy 18 20) : WorkCode).code 0))
def trimRate := bounds.cost+8

theorem removeInterval_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Incremental.Rep (contents read t) S) (fresh : p∉S) (ptr : s.reg 20=root t)
    (left : Handle ids read (s.reg 14) (endRecord true (contents read t) p))
    (right : Handle ids read (s.reg 3) (endRecord false (contents read t) p)) :
    let T := contents read t
    let dead := (obsolete p T).1
    ∃ u w,removeInterval.Runs s u (WindowErase.unit S.card*(dead.length+1)+trimRate) s.size ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap ids read w ∧ contents read w=(removeMany dead T).1 ∧
      u.reg 21=s.reg 14 ∧ u.reg 22=s.reg 3 ∧ u.reg 24=s.reg 24 ∧ u.reg 25=s.reg 25 := by
  let T := contents read t
  let l := endRecord true T p
  let r := endRecord false T p
  let z := ((savedEnds s).put 16 (WindowErase.bound (l.map key))).put 17 (WindowErase.bound (r.map key))
  have prepared := (bounds.sound 0 (bounds_exec chain.catalog s rfl l r left right)).1
  let dead := (obsolete p T).1
  obtain ⟨b,w,walk,root',idx,model,frame,_,_,apart⟩ := WindowErase.clearWindow_runs read _ _ dead S.card t
    (z.base (K:=6)) chain.index (WindowErase.pending rep fresh) rep.size_le rfl rfl ptr rfl rfl
  let m := b.extend (z.extra (K:=6))
  let u := m.put 20 (m.reg 18)
  have lifted := WindowErase.clearWindow.bank_runs (z.extra (K:=6)) walk
  rw [Store.extend_base] at lifted
  have last := ((assign (.copy 18 20) : WorkCode).sound 0 (show _=some u from rfl)).1
  have run := Routine.seq_runs 0 prepared (Routine.seq_runs 0 lifted last)
  have cat := chain.catalog.mono (fun i hi => frame i (Finset.disjoint_left.mp chain.index.disjoint hi))
  have sz : m.size≤s.size := walk.output_size
  refine ⟨u,w,run.mono ?_ ?_,root',⟨⟨idx,cat⟩,Finset.Subset.refl _,fun _ _ => rfl,fun i hi _ => ⟨frame i hi,fun x => hi (apart x)⟩,fun _ _ _ miss => miss⟩,
    model,bank_high (K:=6) z b 21 (by decide),bank_high (K:=6) z b 22 (by decide),
    bank_high (K:=6) z b 24 (by decide),bank_high (K:=6) z b 25 (by decide)⟩
  · unfold trimRate;change bounds.cost+1+(WindowErase.unit S.card*(dead.length+1)+1+1+1)≤WindowErase.unit S.card*(dead.length+1)+(bounds.cost+8);omega
  · change max s.size (max s.size m.size)≤s.size;omega

def commitCut : Routine 26 4 := .seq 0 locateEnds (.seq 0 removeInterval applyPatches)
def cutRate := pairRate true+trimRate+patchRate+WindowErase.candidateRate+deletionRate+48

theorem commitCut_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Incremental.Rep (contents read t) S) (fresh : p∉S) (ptr : s.reg 20=root t)
    (x : s.reg 24=.scalar p.1) (y : s.reg 25=.scalar p.2) :
    let T := contents read t
    let k := (obsolete p T).1.length
    ∃ u w js g,commitCut.Runs s u (cutRate*heightLimit S.card*(k+1)) (s.size+6) ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap js g w ∧ contents g w=(publish T p).1 ∧ js.card ≤ ids.card+3 := by
  let T := contents read t
  let dead := (obsolete p T).1
  let l := endRecord true T p
  let r := endRecord false T p
  obtain ⟨b,look,mem,left,right,br,bx,by_⟩ := locateEnds_runs s p chain rep ptr x y
  obtain ⟨m,sub,trim,rt,c₁,model,ml,mr,mx,my⟩ := removeInterval_runs b p (mem ▸ chain) rep fresh br left right
  have left' : Handle ids read (m.reg 21) l := ml ▸ left
  have right' : Handle ids read (m.reg 22) r := mr ▸ right
  have spec := removeMany_spec dead T rep.wf S.card rep.size_le
  have size := size_le_of_sub rep.wf spec.1 (fun q h => ((spec.2.1 q).mp h).1)
  obtain ⟨u,w,js,g,patch,root',c₂,result,cap⟩ := applyPatches_runs m p l r (end_separation rep fresh) c₁.chain (model ▸ spec.1)
    S.card (model ▸ size.trans rep.size_le) rt (mx.trans bx) (my.trans by_) left' right'
  have whole := Routine.seq_runs 0 look (Routine.seq_runs 0 trim patch)
  have sb : b.size=s.size := congrArg (fun h => h.keys.card) mem
  have sm := trim.output_size
  have dep := height_limit rep.wf (show T.size≤S.card+3 from rep.size_le.trans (Nat.le_add_right ..))
  have search := Nat.mul_le_mul_left (pairRate true) dep
  have positive : 1≤heightLimit S.card := by unfold heightLimit;omega
  have more : 2*(S.card+1).log2+1≤heightLimit S.card := by
    have lg := (Nat.le_log2 (show S.card+4≠0 by omega)).mpr ((Nat.log2_self_le (show S.card+1≠0 by omega)).trans (show S.card+1≤S.card+4 by omega))
    unfold heightLimit;omega
  have scan := Nat.mul_le_mul_right (dead.length+1) (Nat.mul_le_mul_left (WindowErase.candidateRate+deletionRate+32) more)
  refine ⟨u,w,js,g,whole.mono ?_ ?_,root',mem ▸ c₁.trans c₂,?_,cap⟩
  · change pairRate true*(t.depth+1)+8+1+(WindowErase.unit S.card*(dead.length+1)+trimRate+1+patchRate*heightLimit S.card)≤
      cutRate*heightLimit S.card*(dead.length+1)
    unfold WindowErase.unit cutRate
    nlinarith only [search,scan,positive,Nat.mul_le_mul_left trimRate positive,
      Nat.zero_le ((pairRate true+trimRate+patchRate+16)*heightLimit S.card*dead.length)]
  · omega
  · rw [result,model];rfl

end DCH.Incremental.NeighborPayload
