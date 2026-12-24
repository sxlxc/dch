module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseGeometry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseHistorical
import Mathlib.Tactic

/-! Replacing a run preserves the extent certificate needed at the next replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem Model.renew_historical (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none)
    (nonempty : vs ≠ []) :
    ∀ᶠ τ in levels, ∀ gap : Opening x I d τ, matchesRun gap τ l r vs →
      ∃ w, Renewal x d cs c vs τ gap w := by
  filter_upwards [m.classify_historical a geo lane west east,geo] with τ same info
  intro gap run
  have kept := same gap run
  obtain ⟨w,guard,lo,hi⟩ := run.guard nonempty
  obtain ⟨effective,legal,strict,small,sep,pass⟩ := new_chord guard info.2.apart
  obtain ⟨_,_,blk⟩ := m.out.split
  have ev : c.symbolic.evalOption τ = some w := by
    apply SymShortcut.evalOption_eq_some
    · change w.left = c.left.point.eval τ
      rw [show c.left.point = l.point from (congrArg Loc.point blk.left).trans rfl];exact lo
    change w.right = c.right.point.eval τ
    rw [show c.right.point = r.point from (congrArg Loc.point blk.right).trans rfl];exact hi
  have current : (result x d cs c vs).family τ d = insert w (protectedCuts gap) := by
    rw [result,Chord.family _ _ _ _ ev,ite_eq_left rfl,kept]
  exact ⟨w,kept,current,ev,guard,effective,legal,strict,small,current.symm ▸ sep,current.symm ▸ pass⟩

theorem Model.after_discard (m : Model x h root d l r vs gone cs k c g)
    {J : Inputs} (facts : ∀ b, Tracked x J τ b) :
    ∀ b, CutFacts (discard x d cs) J τ b := by
  intro b
  have len : ((discard x d cs).cuts b).length ≤ (x.cuts b).length := by
    by_cases e : d = b
    · subst b
      rw [own,←m.removed.order.length_eq,List.length_append]
      omega
    rw [other e]
  refine ⟨len.trans (facts b).length,fun _ n => (facts b).valid _ (m.previous n),
    fun _ mw => (facts b).active _ (m.subfamily b τ mw),?_⟩
  intro u mu v mv ne
  exact (facts b).apart (m.subfamily b τ mu) (m.subfamily b τ mv) ne

theorem Model.inside_new (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (inc : vs ⊆ x.lane d) (mv : v ∈ x.lane d)
    (mark : (paint c.addr vs v).shortcut = some c.addr) : v ∈ vs := by
  by_contra outside
  change (if v.addr ∈ vs.map Loc.addr then some c.addr else v.shortcut) = some c.addr at mark
  by_cases hit : v.addr ∈ vs.map Loc.addr
  · obtain ⟨w,mem,eq⟩ := List.mem_map.mp hit
    exact outside ((List.inj_on_of_nodup_map (a.lanes d).unique (inc mem) mv eq) ▸ mem)
  rw [ite_eq_right hit] at mark
  obtain ⟨u,mu,addr⟩ := List.mem_map.mp (m.mark a mv outside mark)
  apply m.out.fresh
  rw [←addr]
  exact (m.inventory a).2.1 _ (cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mu,List.mem_cons_self⟩))

theorem Model.inside_old (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (mu : u ∈ (discard x d cs).cuts b)
    (mark : (paint c.addr vs v).shortcut = some u.addr) : v.shortcut = some u.addr := by
  change (if v.addr ∈ vs.map Loc.addr then some c.addr else v.shortcut) = some u.addr at mark
  split at mark
  next =>
    exfalso
    apply m.out.fresh
    rw [Option.some.inj mark]
    exact (m.inventory a).2.1 _ (cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mu,List.mem_cons_self⟩))
  exact mark

theorem Renewal.covers {J : Inputs} {gap : MarkerGap (J.side (!d)).toFinset
    (J.side d).toFinset (x.family τ d)} (p : Renewal x d cs c vs τ gap w)
    (run : matchesRun gap τ l r vs) (mv : v ∈ vs) :
    (v.eval τ).1 ∈ w.extent (upperClosure (J.side d).toFinset) := by
  obtain ⟨E,same,off⟩ := protect gap
  have spec := guardedCut_spec gap E off
  dsimp only at spec
  rw [same,p.guard] at spec
  have pts := spec.1
  have vert (z) (mz : z ∈ gap.eligible (protectedCuts gap)) :
      z ∈ upperVertices (J.side d).toFinset := (mem_vertices.mp (List.mem_filter.mp mz).1).1
  rw [w.extent_of_vertices (vert _ pts.left) (vert _ pts.right)]
  exact pts.bounds _ (run.symm ▸ List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem mv)))

theorem Model.renew_tracked (m : Model x h root d l r vs gone cs k c g)
    {J : Inputs} {gap : MarkerGap (J.side (!d)).toFinset
      (J.side d).toFinset (x.family τ d)}
    (a : State x root h) (info : ∀ b, Tracked x J τ b)
    (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ [])
    (run : matchesRun gap τ l r vs) (p : Renewal x d cs c vs τ gap w) :
    ∀ b, Tracked (result x d cs c vs) J τ b := by
  have facts := p.facts (m.state a lane nonempty) (m.after_discard info) (fun b => (info b).source)
  have inc : vs ⊆ x.lane d := by intro v n;simp [lane,span,n]
  intro b
  refine ⟨facts b,(lane_map (discard x d cs) vs d b).trans (info b).source,?_,?_⟩
  · intro u mu z ev v mv mark
    change v ∈ (x.lane b).map (paint c.addr vs) at mv
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
    change u ∈ (if d = b then [c] else []) ++
      ((discard x d cs).cuts b).map (paintCut c.addr vs) at mu
    rcases List.mem_append.mp mu with fresh | previous
    · split at fresh
      next eq =>
        subst b
        obtain rfl := List.mem_singleton.mp fresh
        cases Option.some.inj (p.eval.symm.trans ev)
        exact p.covers (v:=q) run (m.inside_new (v:=q) a inc mq mark)
      contradiction
    obtain ⟨old,keep,rfl⟩ := List.mem_map.mp previous
    exact (info b).covered old (m.previous keep) z ev q mq (m.inside_old (v:=q) a keep mark)
  intro w mw
  rw [result,Chord.family _ _ _ _ p.eval] at mw
  split at mw
  next eq =>
    subst b
    rcases Finset.mem_insert.mp mw with rfl|hit
    · exact p.strict
    exact (info d).strict _ (m.subfamily _ _ hit)
  exact (info b).strict _ (m.subfamily _ _ mw)

theorem Model.tracked (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked x (I τ) τ b)
    (lane : x.lane d = span pre l vs r tail) (west : l.shortcut = none) (east : r.shortcut = none)
    (nonempty : vs ≠ []) (elig : ReadyRun x I d l r vs) :
    ∀ᶠ τ in levels, (I τ).Legal ∧ ∀ b, Tracked (result x d cs c vs) (I τ) τ b := by
  have single : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ d :=
    geo.mono fun _ info => ⟨info.1,info.2 d⟩
  filter_upwards [geo,elig,m.renew_historical a single lane west east nonempty]
    with τ info gap renew
  obtain ⟨gap,run⟩ := gap
  obtain ⟨_,p⟩ := renew gap run
  exact ⟨info.1,m.renew_tracked a info.2 lane nonempty run p⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
