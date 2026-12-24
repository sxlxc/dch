module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Window
public import DCH.Unified.Merger.PhysMergerFinal.Forward.GapProbe
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Frame
import Mathlib.Tactic

/-! The temporary tree is part of the immutable frame during refinement.
Its keys need not be the unperturbed abscissas of the indexed vertices. -/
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
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Loc} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

structure Index (x : Data) (sd : Bool) (h : Heap) (τ : Params)
    (vs : List Loc) (xs : List Item) (o : Heap) : Prop where
  tree : ∃ root phi, Tree24Model root xs phi o
  labels : Exact.Labels xs vs
  sep : o.Disjoint h
  lane : vs ⊆ x.lane sd
  sorted : vs.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1)
  edges : ∀ v : ColumnRay.Window, v.all = vs → Ribbon.Gap x sd v.l v.r

def At (s : State) (xs : List Item) (d : Span) :=
  bankRegs s 24 = Exact.leaf xs d.lo ∧ bankRegs s 25 = Exact.leaf xs d.hi

def Divided (s : State) (xs : List Item) (k : ℕ) :=
  bankRegs s 16 = Exact.leaf xs (k-1) ∧ bankRegs s 17 = Exact.leaf xs k

def backup : Step R_tp 10 := .seq (.copy (high 13) (high 18)) (.copy (high 12) (high 19))

def search : Machine := .seq (port 27) lookup
  (.seq (port 27) (backup.toRoutine (port 27)) inspect)

def searchFee := gapFee + 17

theorem backup_runs (pl : bankRegs s 13 = .ptr a.cache) (pr : bankRegs s 12 = .ptr b.cache) :
    ∃ t, (backup.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      bankRegs t 18 = .ptr a.cache ∧ bankRegs t 19 = .ptr b.cache ∧
      ∀ i, i ≠ 18 → i ≠ 19 → bankRegs t i = bankRegs s i := by
  let t := (s.put (high 18) (.ptr a.cache)).put (high 19) (.ptr b.cache)
  change s.reg (high 13) = _ at pl
  change s.reg (high 12) = _ at pr
  have ex : backup.exec s = some t := by
    simp (disch := apply Exact.high_ne;decide) [backup,Step.exec,t,Store.put,pl,pr]
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_,?_,?_⟩
  · change t.reg (high 18) = _
    simp [t,Store.put,Exact.high_ne (show (18 : Fin 32) ≠ 19 by decide)]
  · exact Function.update_self ..
  intro i a b
  change t.reg (high i) = s.reg (high i)
  simp [t,Store.put,Exact.high_ne a,Exact.high_ne b]

variable {lo hi : ℝ}

theorem Index.search_runs (idx : Index x (!sd) h τ vs xs o)
    (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (heap : Seed.Contains o s.heap) (sub : Seed.Contains h s.heap)
    (vertex : w.eval τ ∈ upperVertices S) (dom : InnerSpan (UpperChain T) (w.eval τ).1)
    (cw : TaggedPointRow h w.cache w.point) (args : (Exact.point w).loaded s)
    (xp : ∀ z ∈ ClippedChain T ∅, Exact.XSign true (Exact.point w) τ (loc z))
    (ss : ∀ u v, Adjacent (ClippedChain T ∅) u v →
      Exact.SideSign true (Exact.point w) τ (loc u) (loc v))
    (nil : bankRegs s 15 = .nil) (at_ : At s xs d)
    (hold : d.Holds τ vs lo hi) (lt : lo < (w.eval τ).1) (gt : (w.eval τ).1 < hi) :
    ∃ t k, search.Runs s t (d.cost k + searchFee) s.size ∧ t.heap = s.heap ∧
      (∀ i : Fin 32, i.val ≤ 11 → bankRegs t i = bankRegs s i) ∧
      Divided t xs k ∧ Divides d τ vs lo hi (w.eval τ) k ∧
      (low t).reg 14 = Shadow.bit (flag T H τ w) ∧
      (flag T H τ w = true → Wing.Found true T ∅ τ loc w t) ∧
      (flag T H τ w = false → Located x (!sd) τ t (w.eval τ)) := by
  obtain ⟨v,rfl,br,split⟩ := hold.window idx.sorted lt gt
  obtain ⟨_,_,model⟩ := idx.tree
  obtain ⟨eq,sep⟩ := BackChain.split_of_sub heap
  let f := Arena.clearedRows s.heap o.keys.toList
  have inc : Seed.Contains h f := by
    intro i row rd
    have off : i ∉ o := fun m => idx.sep _ m (Finmap.mem_of_lookup_eq_some rd)
    unfold f
    simp [Arena.clearedRows_lookup,Finmap.mem_keys,off,sub _ _ rd]
  have lane := data.contact.other
  have cell : ∀ z ∈ v.all, Exact.TaggedLocator f z := by
    intro z m
    have mz := idx.lane m
    obtain ⟨_,_,parts⟩ := List.append_of_mem mz
    obtain ⟨_,lk,_,pay,_⟩ := lane.pin.links _ _ _ parts
    obtain ⟨_,ca,fields⟩ := lane.pin.caches _ mz
    exact ⟨⟨_,inc _ _ lk,pay⟩,_,inc _ _ ca,fields⟩
  have xs' : ∀ z ∈ v.all, Exact.XSign true (Exact.point w) τ z := by
    intro z m
    have mem : z.eval τ ∈ ClippedChain T ∅ := by
      rw [Contact.raw_chain,←mem_upperChain,←lane.chain.order]
      exact List.mem_map_of_mem (idx.lane m)
    simpa only [access.inverse _ (idx.lane m)] using xp _ mem
  have cf : TaggedPointRow f w.cache w.point := by
    obtain ⟨_,rd,fields⟩ := cw
    exact ⟨_,inc _ _ rd,fields⟩
  obtain ⟨u,go,found⟩ := lookup_runs (q:=Exact.point w) model idx.labels eq sep args
    ⟨cf,cf,cf,cf⟩ cell br xs' split.1 split.2.1 (by rw [idx.labels.length];exact hold.upper) at_.1 at_.2
  obtain ⟨m,save,hp,l,r,keep⟩ := backup_runs found.west found.east
  have eqm := hp.trans found.heap
  have km (i : Fin 32) (a : i.val ≤ 11 ∨ i = 15) : bankRegs m i = bankRegs s i :=
    (keep i (by omega) (by omega)).trans (found.bank i (by omega) (by omega) (by omega)
      (by omega) (by omega))
  have ready : Held h w v.l v.r m := by
    refine ⟨by rw [eqm];exact sub,?_,(km _ (by decide)).trans nil,l,r⟩
    unfold Exact.Query.loaded
    rw [km 6 (by decide),km 7 (by decide),km 8 (by decide),km 9 (by decide)]
    exact args
  have edge := idx.edges v rfl
  have trial : Gap x (!sd) h S T H τ loc w v.l v.r :=
    ⟨data.clipped.1,access,data.contact.paths,data.cuts,vertex,dom,edge,br.left,br.right,cw,xp,ss⟩
  obtain ⟨t,test,kt,bit,raw,clear⟩ := trial.inspect_runs ready
  refine ⟨_,v.left.length,(Routine.seq_runs _ go (Routine.seq_runs _ save test)).mono
    (by unfold searchFee;omega) (max_le le_rfl (max_le go.output_size (save.output_size.trans go.output_size))),
    kt.1.trans eqm,fun i h => (kt.2 i (by omega) (by omega)).trans (km _ (.inl h)),
    ⟨?_,?_⟩,split,bit,raw,?_⟩
  · exact (kt.2 _ (by decide) (by decide)).trans ((keep _ (by decide) (by decide)).trans found.pred)
  · exact (kt.2 _ (by decide) (by decide)).trans ((keep _ (by decide) (by decide)).trans found.succ)
  intro e
  exact ⟨_,_,edge.left,edge.right,edge,br.left,br.right,clear e⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
