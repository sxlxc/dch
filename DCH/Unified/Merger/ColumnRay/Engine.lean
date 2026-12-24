module
public import DCH.Unified.Merger.ColumnRay.Both
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

def splitAndShootRoutine : Program := .seq (port 27) splitRoutine both

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame o : Rows} {sd : Bool} {τ : Params} {a b : Shot} {v : Window}
  {s : StoreCol} {phi : ℕ} {w : Loc}

/-- Ports 0, 24, 25 contain the tree, port 28 the pivot cache.
Saved ports 10 and 11 contain the left and right child site addresses.
The split returns both endpoint triples in the preserved bank. -/
theorem splitAndShootRoutine_runs (input : Input (low s) v w phi o frame)
    (h : Brackets τ v w) (origin : w.eval τ = c.origin)
    (site : Site x sd τ f frame c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t q z splitWork rayWork,
      splitAndShootRoutine.Runs s t (splitWork + rayWork) (splitPeak v frame) ∧
      Output x sd τ f frame c a b v t q z ∧
      splitWork + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + C_col_split ∧
      rayWork ≤ rayCost x sd τ c a b v ∧
      w.eval τ ∈ interior (clippedRegion (upperClosure T) G) ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  obtain ⟨u,l,r,q,z,k,one,heap,dl,df,pair,lptr,rptr,bill⟩ := splitRoutine_runs input h
  obtain ⟨t,i,two,out,cost⟩ := both_runs site heap dl df pair (lptr.trans ha) (rptr.trans hb)
  exact ⟨t,q,z,k,1+i,(Routine.seq_runs (port 27) one two).mono (by omega)
    (max_le le_rfl one.output_size),out,bill,cost,origin.symm ▸ c.inside,site.disjoint⟩

theorem built_reserve {vs : List Loc} (built : Built s vs vs.length) :
    ∃ t h q k, buildColumnTreeRoutine.Runs s t k (s.size+C_col_space*(1+vs.length)) ∧
      t.heap = h ∪ s.heap ∧ h.Disjoint s.heap ∧
      ColumnTree ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) vs q h ∧
      k + reserve vs.length q ≤
        (C_col_build + rate_col*C_col_phi + 3*sizeRate)*(1+vs.length) := by
  obtain ⟨t,h,q,k,run,heap,dis,tree,work,pot⟩ := built
  have credit := Nat.mul_le_mul_left rate_col pot
  have size := reserve_linear vs.length q
  rw [←Nat.mul_assoc] at credit
  refine ⟨_,_,_,_,run,heap,dis,tree,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add (3*sizeRate)]
  omega

end DCH.Unified.Merger.ColumnRay
