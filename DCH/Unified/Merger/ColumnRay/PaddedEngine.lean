module
public import DCH.Unified.Merger.ColumnRay.Stage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DisjointCoreFront CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

def splitAndShootPaddedRoutine : Program := .seq (port 27)
  (.seq (port 27) (Exact.pointLoad.toRoutine (port 27))
    (.seq (port 27) (Exact.locate true) (Exact.stageRays.toRoutine (port 27)))) Exact.bothAt

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame o : Rows} {sd : Bool} {τ : Params} {a b : Shot} {v : Window}
  {s : StoreCol} {phi : ℕ} {w : Loc}

/-- Port 28 holds the pivot cache. Saved ports 10 and 11 hold the child sites.
The returned halves use the register layout of Exact.Pair. -/
theorem splitAndShootPaddedRoutine_runs (base : Exact.Ready s v phi o frame)
    (ptr : (low s).reg 28 = .ptr w.cache) (ca : Shadow.Cache frame w)
    (h : Exact.Bracket τ v (w.eval τ)) (xs : ∀ a ∈ v.all, Exact.XSign true (Exact.point w) τ a)
    (origin : w.eval τ = c.origin)
    (site : Site x sd τ f frame c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t q z splitWork rayWork,
      splitAndShootPaddedRoutine.Runs s t (splitWork + rayWork) (splitPeak v frame) ∧
      Exact.Output x sd τ f frame c a b v t q z ∧
      splitWork + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + Exact.splitCharge true + 12 ∧
      rayWork ≤ rayCost x sd τ c a b v ∧
      w.eval τ ∈ interior (clippedRegion (upperClosure T) G) ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  obtain ⟨u,prep,input,ha',hb'⟩ := Exact.pointLoad_runs base ptr ca h xs
  obtain ⟨y,l,r,q,z,k,go,hp,dl,df,pair,keep,pl,pr,bill⟩ := Exact.locate_runs input
  obtain ⟨m,save,hm,pm,a',b',pa,pb⟩ := Exact.stageRays_runs pair pl pr
  obtain ⟨t,i,fire,out,cost⟩ := Exact.bothAt_runs site (hm.trans hp) dl df pm
    (a'.trans ((keep 10 (by decide) (by decide)).trans (ha'.trans ha)))
    (b'.trans ((keep 11 (by decide) (by decide)).trans (hb'.trans hb))) pa pb
  have le : s.size ≤ splitPeak v frame := by
    obtain ⟨g,m,pad,_,core⟩ := base.tree.model
    obtain ⟨items,model,e,_⟩ := core.unpack
    have len : items.length = m.length := by simpa [entries,columns] using congrArg List.length e
    have := model.card_le
    rw [Store.size,base.heap,rows_union_card base.sep,splitPeak,pad.parts]
    simp only [List.length_append];omega
  have split := (Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) go save)).mono
    le_rfl (max_le le (max_le le_rfl go.output_size))
  exact ⟨t,q,z,k+12,1+i,(Routine.seq_runs (port 27) split fire).mono (by omega)
    (max_le le_rfl split.output_size),out,by omega,cost,origin.symm ▸ c.inside,site.disjoint⟩

end DCH.Unified.Merger.ColumnRay
