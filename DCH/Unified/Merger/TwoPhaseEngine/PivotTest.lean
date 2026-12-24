module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalk
public import DCH.Merger.SiteEqualities
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply PerturbCmp Overlay FingerTree24Mut Filter
open TieBookWrapper (Heap)
open scoped Classical

variable {s : State} {h : Heap} {a b w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {loc : Point → Loc}

/-- Compare the pivot with the actual visible edge returned by the walk. -/
def aboveArgs : Step R_tp 10 := .seqList [
  .copy (high 13) (port 0),.copy (high 12) (port 1),.copy (high 8) (port 2)]

def aboveAt : Machine := .seq (port 27) (aboveArgs.toRoutine (port 27)) (embed (checkCode aboveCode))

theorem aboveAt_runs (pa : bankRegs s 13 = .ptr a.cache) (pb : bankRegs s 12 = .ptr b.cache)
    (pw : bankRegs s 8 = .ptr w.cache) (ca : TaggedPointRow h a.cache a.point)
    (cb : TaggedPointRow h b.cache b.point) (cw : TaggedPointRow h w.cache w.point)
    (sub : CertRefine.Seed.Contains h s.heap) :
    ∃ t, aboveAt.Runs s t (6+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      bankRegs t = bankRegs s ∧ (low t).reg 14 = Shadow.bit (aboveBit a b w) := by
  let u := ((s.put (port 0) (.ptr a.cache)).put (port 1) (.ptr b.cache)).put (port 2) (.ptr w.cache)
  simp only [bankRegs,Fusion.reg_saved] at pa pb pw
  have prep : (aboveArgs.toRoutine (port 27)).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp [aboveArgs,Step.seqList,Step.exec,Store.put,high,apart,u,pa,pb,pw])).1
  have sv : saved u = saved s := by funext j;simp [Fusion.reg_saved,u,Store.put,apart]
  obtain ⟨_,la,fa⟩ := ca
  obtain ⟨_,lb,fb⟩ := cb
  obtain ⟨_,lw,fw⟩ := cw
  have args : Shadow.Loaded ![0,1,2] (base16 (low u)) ![a.point,b.point,w.point] := by
    intro i;fin_cases i
    · exact ⟨_,_,rfl,sub _ _ la,fa⟩
    · exact ⟨_,_,rfl,sub _ _ lb,fb⟩
    exact ⟨_,_,rfl,sub _ _ lw,fw⟩
  obtain ⟨_,run,hp,out,_⟩ := check_runs (s:=low u) (Shadow.check_exec polyOrient args false)
  obtain ⟨t,call,e,k⟩ := embed_runs (s:=u) run
  refine ⟨t,(Routine.seq_runs (port 27) prep call).mono le_rfl (max_le le_rfl le_rfl),
    (congrArg Store.heap e).trans hp,funext fun j => congrFun (k.trans sv) _,?_⟩
  rw [e];exact out

theorem pivot_sides (xs ys : List Loc) :
    ∀ᶠ τ in levels, ∀ w ∈ xs, ∀ a ∈ ys, ∀ b ∈ ys, Exact.SideSign true (Exact.point w) τ a b := by
  apply (Filter.eventually_all_finite xs.finite_toSet).mpr
  intro w _
  apply (Filter.eventually_all_finite ys.finite_toSet).mpr
  intro a _
  apply (Filter.eventually_all_finite ys.finite_toSet).mpr
  intro b _
  exact (Exact.signs true (Exact.point w) ⟨[],a,b,[]⟩).mono fun _ h => h.2

def height (T : Finset Point) (H : Finset Shortcut) (p : Point) :=
  roof (UpperChain (discretize T H)) p.1

theorem Found.test (found : Found true T H τ loc w s) (path : Path true T H τ h loc)
    (pw : bankRegs s 8 = .ptr w.cache) (cw : TaggedPointRow h w.cache w.point)
    (sub : CertRefine.Seed.Contains h s.heap)
    (sign : ∀ a b, Adjacent (ClippedChain T H) a b →
      Exact.SideSign true (Exact.point w) τ (loc a) (loc b)) :
    ∃ t, aboveAt.Runs s t (6+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      bankRegs t = bankRegs s ∧
      (low t).reg 14 = Shadow.bit (decide (height T H (w.eval τ) ≤ (w.eval τ).2)) := by
  obtain ⟨a,b,edge,⟨_,lo,hi⟩,pa,pb⟩ := found
  obtain ⟨t,run,hp,keep,out⟩ := aboveAt_runs (a:=loc a) (b:=loc b) (w:=w) pa pb pw
    (path.cache a edge.1) (path.cache b edge.2.1) cw sub
  have l := path.eval a edge.1
  have r := path.eval b edge.2.1
  have spec := aboveBit_spec (a:=loc a) (b:=loc b) (w:=w) (τ:=τ)
    (by rw [l,r];exact edge.2.2.1) (sign a b edge)
  rw [l,r] at spec
  rw [l] at lo
  rw [r] at hi
  have adj : Adjacent (upperVertices (discretize T H)) a b := by
    simpa only [ClippedChain,upperVertices,discretize_exact] using edge
  rw [←edge_roof adj ⟨lo,hi.le⟩] at spec
  exact ⟨t,run,hp,keep,out.trans (congrArg Shadow.bit (Bool.eq_iff_iff.mpr
    (spec.trans decide_eq_true_iff.symm)))⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
