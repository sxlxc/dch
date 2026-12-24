module
public import DCH.Unified.Merger.TwoPhaseEngine.ActiveRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {a b : ColumnRay.Shot} {v : ColumnRay.Window} {k : Cut} {i m : ℕ} {east : Bool}

/-- The same program performs the two direct or continued shots.
The guards need not be consecutive and the covered locators may coincide. -/
theorem shootActive_runs (fa : ActiveRay τ k c a true) (fb : ActiveRay τ k c b false)
    (inc : Seed.Contains f s.heap) (sort : v.all.Pairwise (Scan.Before τ))
    (left : CutRay x sd τ f c a true k i v.l v.left)
    (right : CutRay x sd τ f c b false k m v.r v.right)
    (fst : Present s.heap a true) (snd : Present s.heap b false)
    (sep : (a.cells true).Disjoint (b.cells false))
    (lc : Backlink f v.l) (rc : Backlink f v.r)
    (l : ∃ row, f.lookup v.l.addr = some row ∧ row 1 = .ptr i)
    (r : ∃ row, f.lookup v.r.addr = some row ∧ row 3 = .ptr m)
    (gap : i ≠ v.r.addr)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    let ls := Billed x sd τ c a true k v.left
    let rs := Billed x sd τ c b false k v.right
    ∃ t n mid, (shootGeneral east).Runs s t n s.size ∧
      Hardware.Audited (shootGeneral east) s t n s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ p, p ∈ t.heap ↔ p ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      (Scan.side a.line k.left = false →
        t.heap.lookup a.line.addr = some (lineRow (hitLine a.line k)) ∧ ls = []) ∧
      (Scan.side b.line k.right = false →
        t.heap.lookup b.line.addr = some (lineRow (hitLine b.line k)) ∧ rs = []) ∧
      n ≤ 198 + C_slice * (ls.length + rs.length + 8) ∧ ls.Disjoint rs := by
  intro ls rs
  obtain ⟨_,cl,al⟩ := lc
  obtain ⟨_,cr,ar⟩ := rc
  obtain ⟨_,lr,nxt⟩ := l
  obtain ⟨_,rr,prev⟩ := r
  have starts : Starts s.heap v.l v.r (.ptr i) (.ptr m) := by
    refine ⟨_,inc _ _ lr,?_⟩
    rw [nxt,ite_eq_right (by simp [gap])]
    exact ⟨_,inc _ _ rr,rfl,prev.symm⟩
  obtain ⟨lo,pl,hitl⟩ := left.active_route fa
  obtain ⟨hi,pr,hitr⟩ := right.active_route fb
  have pair : GeneralPair x sd τ f s.heap c a b v ls rs lo hi :=
    ⟨inc,sort,left.setup,right.setup,fst,snd,sep,⟨_,inc _ _ cl,al⟩,⟨_,inc _ _ cr,ar⟩,
      _,_,starts,pl,pr⟩
  obtain ⟨t,n,mid,run,log,ml,mr,dom,sub,dl,dr,wl,wr,bill,dis⟩ :=
    shootGeneral_runs pair ha hb pa pb
  refine ⟨t,n,mid,run,log,ml,mr,dom,sub,dl,dr,?_,?_,bill,dis⟩
  · intro hit
    exact ⟨(hitl hit) ▸ wl,by simp [ls,Billed,outerTip,hit]⟩
  intro hit
  exact ⟨(hitr hit) ▸ wr,by simp [rs,Billed,outerTip,hit]⟩

theorem shootCovered_runs (face : CutSurface τ k c)
    (inc : Seed.Contains f s.heap) (sort : v.all.Pairwise (Scan.Before τ))
    (left : CutRay x sd τ f c a true k i v.l v.left)
    (right : CutRay x sd τ f c b false k m v.r v.right)
    (fst : Present s.heap a true) (snd : Present s.heap b false)
    (sep : (a.cells true).Disjoint (b.cells false))
    (lc : Backlink f v.l) (rc : Backlink f v.r)
    (l : ∃ row, f.lookup v.l.addr = some row ∧ row 1 = .ptr i)
    (r : ∃ row, f.lookup v.r.addr = some row ∧ row 3 = .ptr m)
    (gap : i ≠ v.r.addr)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    let ls := Billed x sd τ c a true k v.left
    let rs := Billed x sd τ c b false k v.right
    ∃ t n mid, (shootGeneral east).Runs s t n s.size ∧
      Hardware.Audited (shootGeneral east) s t n s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ p, p ∈ t.heap ↔ p ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      (Scan.side a.line k.left = false →
        t.heap.lookup a.line.addr = some (lineRow (hitLine a.line k)) ∧ ls = []) ∧
      (Scan.side b.line k.right = false →
        t.heap.lookup b.line.addr = some (lineRow (hitLine b.line k)) ∧ rs = []) ∧
      n ≤ 198 + C_slice * (ls.length + rs.length + 8) ∧ ls.Disjoint rs := by
  exact shootActive_runs face.active face.active inc sort left right fst snd sep lc rc l r gap
    ha hb pa pb

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
