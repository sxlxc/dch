module
public import DCH.Unified.Merger.TwoPhaseEngine.PaddedRelease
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


open ColumnRay CertRefine DisjointCoreTwoPhase.Scan
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame o g : Heap} {sd back : Bool} {τ : Params} {a b j : ColumnRay.Shot}
  {v : ColumnRay.Window} {s : State} {phi : ℕ} {w : Loc}

private theorem restrict (done : ColumnRay.Done x sd τ c j back g)
    (sub : Seed.Contains frame g) (mem : ∀ i ∈ j.cells back, i ∈ frame) :
    ColumnRay.Done x sd τ c j back frame := by
  have same (i) (m : i ∈ j.cells back) : frame.lookup i = g.lookup i := by
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (mem _ m)
    exact lk.trans (sub _ _ lk).symm
  obtain ⟨p,q,rt,l,r,out⟩ := done
  refine ⟨p,q,rt,l,r,?_⟩
  rw [same j.site.addr (by simp [ColumnRay.Shot.cells]),same (j.bound back).addr (by simp [ColumnRay.Shot.cells]),
    same j.line.addr (by simp [ColumnRay.Shot.cells])]
  exact out

/-- Last use of a split window. The only surviving writes are to the
two ray descriptors, with the exact bound and oriented line witnesses. -/
def shootAndRelease : Machine := .seq (port 27) splitAndShootRoutine releasePair

theorem shootAndRelease_runs (input : ColumnRay.Input (low s) v w phi o frame)
    (br : Brackets τ v w) (origin : w.eval τ = c.origin)
    (site : Site x sd τ f frame c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t k mid, shootAndRelease.Runs s t k (splitPeak v frame) ∧
      Hardware.Audited shootAndRelease s t k (splitPeak v frame) ∧
      Changes (a.cells true) frame mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ frame) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) ∧
      k ≤ reserve v.all.length phi + C_col_split + rayCost x sd τ c a b v +
        C_col_free*(2+v.all.length)+2 := by
  obtain ⟨u,q,z,i,j,shot,out,fee,cost,_,dis⟩ := splitAndShootRoutine_runs input br origin site ha hb
  obtain ⟨l,r,mid,rest,heap,dl,df,pair,left,right,dom,sub⟩ := out.heaps
  obtain ⟨t,k,free,_,hp,_,bill⟩ := releasePair_runs pair heap dl df
  have call := (Routine.seq_runs (port 27) shot free).mono le_rfl (max_le le_rfl shot.output_size)
  refine ⟨t,_,mid,call,Hardware.audited call,left,?_⟩
  rw [hp]
  exact ⟨right,dom,sub,restrict out.left (included heap df)
    (fun i m => (dom _).mpr (site.fst.mem i m)),restrict out.right (included heap df)
      (fun i m => (dom _).mpr (site.snd.mem i m)),dis,by omega⟩

def paddedShootAndRelease : Machine := .seq (port 27) splitAndShootPaddedRoutine releasePair

theorem paddedShootAndRelease_runs (input : Exact.Ready s v phi o frame)
    (ptr : (low s).reg 28 = .ptr w.cache) (ca : Shadow.Cache frame w)
    (br : Exact.Bracket τ v (w.eval τ))
    (xs : ∀ y ∈ v.all, Exact.XSign true (Exact.point w) τ y)
    (origin : w.eval τ = c.origin)
    (site : Site x sd τ f frame c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t k mid, paddedShootAndRelease.Runs s t k (splitPeak v frame) ∧
      Hardware.Audited paddedShootAndRelease s t k (splitPeak v frame) ∧
      Changes (a.cells true) frame mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ frame) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) ∧
      k ≤ reserve v.all.length phi + Exact.splitCharge true + 12 + rayCost x sd τ c a b v +
        C_col_free*(2+v.all.length)+2 := by
  obtain ⟨u,q,z,i,j,shot,out,fee,cost,_,dis⟩ := splitAndShootPaddedRoutine_runs input ptr ca br xs origin site ha hb
  obtain ⟨l,r,mid,rest,heap,dl,df,pair,left,right,dom,sub⟩ := out.heaps
  obtain ⟨t,k,free,_,hp,_,bill⟩ := releasePaddedPair_runs pair heap dl df
  have call := (Routine.seq_runs (port 27) shot free).mono le_rfl (max_le le_rfl shot.output_size)
  refine ⟨t,_,mid,call,Hardware.audited call,left,?_⟩
  rw [hp]
  exact ⟨right,dom,sub,restrict out.left (included heap df)
    (fun i m => (dom _).mpr (site.fst.mem i m)),restrict out.right (included heap df)
      (fun i m => (dom _).mpr (site.snd.mem i m)),dis,by omega⟩

end DCH.Unified.Merger.TwoPhaseEngine
