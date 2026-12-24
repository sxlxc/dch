module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Table
import Mathlib.Tactic

/-! The divided splitter exposes the pivot and both child headers. A
rank search and two constant-cost edge tests determine the branch. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {z : SiteData} {u : State} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

def beginSearch : Step R_tp 10 := .seqList [
  .copy (port 0) (high 10), .read (port 0) 9 (high 11),
  .read (port 0) 3 (port 1), .read (port 1) 1 (high 6),
  .copy (high 6) (high 7), .copy (high 6) (high 8), .copy (high 6) (high 9),
  .clear (high 15)]

theorem beginSearch_runs (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (at_ : At s xs d) :
    ∃ y, (beginSearch.toRoutine (port 27)).Runs s y 15 s.size ∧ y.heap = t.heap ∧
      (Exact.point (l.bound true).vertex).loaded y ∧ bankRegs y 15 = .nil ∧
      bankRegs y 10 = .ptr l.site.addr ∧ bankRegs y 11 = .ptr r.site.addr ∧ At y xs d := by
  have hdr := br.left.site
  have bound := br.left.bound
  have link : l.work = .ptr r.site.addr := by
    have h := br.link
    rw [field,hdr] at h
    exact h
  have h3 : l.header l.l l.r 3 = .ptr (l.bound true).addr := rfl
  have h9 : l.header l.l l.r 9 = .ptr r.site.addr := link
  let w := Word.ptr (l.bound true).vertex.cache
  have h1 : boundRow (l.bound true) l.stop 1 = w := rfl
  let a := ((s.put (high 10) (.ptr l.site.addr)).put (high 11) (.ptr r.site.addr)).put
    (port 1) (.ptr (l.bound true).addr)
  let b := (((a.put (high 6) w).put (high 7) w).put (high 8) w).put (high 9) w
  let y := b.put (high 15) .nil
  have ne (i j : Fin 32) : high i ≠ port j := apart _ _
  have ev : beginSearch.exec s = some y := by
    simp (disch := first | exact ne _ _ | exact (ne _ _).symm |
      apply Exact.high_ne;decide | apply Fusion.ports;decide)
      [beginSearch,Step.seqList,Step.exec,Store.put,head,hp,hdr,bound,h3,h9,h1,y,b,a]
  refine ⟨y,(Step.sound _ _ ev).1,hp,?_⟩
  simp (disch := first | exact apart _ _ | apply Fusion.slots_ne;decide)
    [bankRegs,high,Fusion.reg_saved,Exact.Query.loaded,Exact.point,At,y,b,a,Store.put,w] at at_ ⊢
  exact at_


def detect : Machine := .seq (port 27) (beginSearch.toRoutine (port 27))
  (.seq (port 27) Forward.search (markSplit.toRoutine (port 27)))

def detectFee := searchFee + 31

variable {w : Word} {q : PayloadQuery j.state j.a j.d}

theorem detect_runs (W : EdgeWindows S (discretize T H)) (fork : Fork s t j w g n i l r)
    (src : Source x sd τ s j w g n) (free : q.colors.Uncolored (i+1))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (vis : Sight j τ g h loc start)
    (data : Ribbon.Scanner x sd τ h S T H loc) (access : Ribbon.Locator x (!sd) τ loc)
    (idx : Index x (!sd) h τ vs xs o) (sub : Seed.Contains o t.heap)
    (hp : u.heap = t.heap) (head : u.reg (port 0) = .ptr l.site.addr)
    (at_ : At u xs d) (hold : d.Holds τ vs j.a.point.1 j.d.point.1) :
    let v := j.state.rows.get i free.real.2
    ∃ y k e f ls rs mid count,
      Children W j.a j.d v (j.state.rows.left (i+1) free.real.2)
        (j.state.rows.right (i+1) free.real.2) e f ls rs mid count ∧
      detect.Runs u y (d.cost k + detectFee) u.size ∧
      y.reg (port 0) = .ptr l.site.addr ∧ bankRegs y 10 = .ptr l.site.addr ∧
      bankRegs y 11 = .ptr r.site.addr ∧ y.reg (port 14) = Shadow.bit (!mid.isEmpty) ∧
      ((!mid.isEmpty) = true → FacingPorts y l r) ∧
      y.heap = (if !mid.isEmpty then flagged l r t.heap else t.heap) ∧
      Divided y xs k ∧ Divides d τ vs j.a.point.1 j.d.point.1 v.p k ∧
      ((!mid.isEmpty) = true → ∃ p ∈ j.z.inner, p.eval τ = v.p ∧
        Wing.Found true T ∅ τ loc p y ∧ bankRegs y 6 = .ptr p.cache) ∧
      ((!mid.isEmpty) = false → Located x (!sd) τ y v.p) ∧
      1 + probeBudget S j.a.point.1 e.point.1 + probeBudget S f.point.1 j.d.point.1 ≤ j.budget := by
  intro v
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,e,f,ls,rs,mid,count,kids,_,_,_,_,_,_,_,_,dec⟩ := br.children free src.rows src.points W model
  obtain ⟨_,hi,cache,eq,pos,_⟩ := br.geometry free src.rows src.points
  let p := j.z.inner[i]
  have mp : p ∈ j.z.inner := List.getElem_mem hi
  have ep : p.eval τ = v.p := eq
  obtain ⟨m,go,mh,loaded,nil,pl,pr,atM⟩ := beginSearch_runs br hp head at_
  have args : (Exact.point p).loaded m := by
    simpa only [Exact.point,Exact.Query.loaded,cache,p] using loaded
  have inc : Seed.Contains h m.heap := by
    rw [mh]
    exact fun _ _ rd => br.sub _ _ (vis.sub _ _ rd)
  have dom : InnerSpan (UpperChain T) (p.eval τ).1 := by
    rw [ep]
    exact (discretize_innerSpan (T:=T) (H:=H) _).mp (model.outerSpan _ (Set.Ioo_subset_Icc_self pos))
  obtain ⟨z,k,find,hz,keep,div,split,bit,raw,clear⟩ :=
    idx.search_runs data access (mh.symm ▸ sub) inc (by rw [ep];exact v.ray.vertex)
      dom (vis.cached _ mp) args (vis.xs _ mp) (vis.ss _ mp) nil atM hold
      (by rw [ep];exact pos.1) (by rw [ep];exact pos.2)
  have yes : flag T H τ p = !mid.isEmpty := by rw [flag,ep];exact kids.flag
  rw [yes] at bit raw clear
  obtain ⟨y,mark,root,bank,flag,ports,out,_⟩ := br.mark (hz.trans mh)
    ((keep _ (by decide)).trans pl) ((keep _ (by decide)).trans pr) bit
  refine ⟨_,k,e,f,ls,rs,mid,count,kids,(Routine.seq_runs _ go (Routine.seq_runs _ find mark)).mono
    (by unfold detectFee;omega) (max_le le_rfl (max_le go.output_size
      (find.output_size.trans go.output_size))),root,(congrFun bank _).trans ((keep _ (by decide)).trans pl),
    (congrFun bank _).trans ((keep _ (by decide)).trans pr),flag,ports,out,?_,ep ▸ split,?_,?_,dec⟩
  · unfold Divided
    rw [bank]
    exact div
  · intro inv
    refine ⟨p,mp,ep,?_,(congrFun bank _).trans ((keep _ (by decide)).trans args.1)⟩
    unfold Wing.Found
    rw [bank]
    exact raw inv
  intro reg
  unfold Located
  rw [bank,←ep]
  exact clear reg

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
