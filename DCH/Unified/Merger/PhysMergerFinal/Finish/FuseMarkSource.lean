module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRetained
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}

def Legacy (x : Data) (d : Bool) (v : Loc) (c : Cut) :=
  ∃ p ∈ x.lane d, ∃ q ∈ x.cuts d, p.point = v.point ∧
    q.left.point = c.left.point ∧ q.right.point = c.right.point ∧
    (v.shortcut = some c.addr ↔ p.shortcut = some q.addr)

def InheritedMarks (x dst : Data) :=
  ∀ b, ∀ v ∈ dst.lane b, ∀ c ∈ dst.cuts b, Legacy x b v c ∨
    (c.left.point ∈ (dst.lane b).map Loc.point ∧ c.right.point ∈ (dst.lane b).map Loc.point)

theorem InheritedMarks.refl (x : Data) : InheritedMarks x x :=
  fun _ _ m _ n => .inl ⟨_,m,_,n,rfl,rfl,rfl,Iff.rfl⟩

theorem InheritedMarks.trans {z : Data} (first : InheritedMarks x dst)
    (last : InheritedMarks dst z)
    (eq : ∀ b, (z.lane b).map Loc.point = (dst.lane b).map Loc.point) :
    InheritedMarks x z := by
  intro b v mv c mc
  rcases last b _ mv _ mc with ⟨p,mp,q,mq,ep,el,er,hit⟩|new
  · rcases first b _ mp _ mq with ⟨w,mw,u,mu,pw,lw,rw,hw⟩|seen
    · exact .inl ⟨_,mw,_,mu,pw.trans ep,lw.trans el,rw.trans er,hit.trans hw⟩
    right;rw [eq,←el,←er];exact seen
  exact .inr new

theorem Deletion.inherited (m : Deletion x h root d vs gone cs k) (st : Chord.State x root h)
    (sub : vs ⊆ x.lane d) : InheritedMarks x (cleared x d cs vs) := by
  intro b v mv z mz
  rw [cleared_cuts] at mz
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
  change v ∈ (x.lane b).map (wipe vs) at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  refine .inl ⟨_,mw,_,m.previous mq,rfl,rfl,rfl,?_⟩
  change (if w.addr ∈ vs.map Loc.addr then none else w.shortcut) = some q.addr ↔ _
  split
  next yes => simp [m.survivor st mq (st.mem_marked mw sub yes).1]
  exact Iff.rfl

theorem Model.inherited (m : Model x h root d l r vs gone cs k c g)
    (st : Chord.State x root h) (lane : x.lane d = span pre l vs r tail) :
    InheritedMarks x (result x d cs c vs) := by
  intro b v mv z mz
  have sub : vs ⊆ x.lane d := fun w hit => by simp [lane,span,hit]
  change z ∈ (if d = b then [c] else []) ++ ((discard x d cs).cuts b).map (paintCut c.addr vs) at mz
  rcases List.mem_append.mp mz with birth|old
  · split at birth
    next eq =>
      subst b;cases List.mem_singleton.mp birth
      obtain ⟨_,_,block⟩ := m.out.split
      right
      change _ ∈ ((x.lane d).map (paint c.addr vs)).map Loc.point ∧ _
      rw [show ((result x d cs c vs).lane d).map Loc.point = (x.lane d).map Loc.point from paint_points,
        paint_points,lane,block.left,block.right]
      simp [span]
    contradiction
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp old
  change v ∈ (x.lane b).map (paint c.addr vs) at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  refine .inl ⟨_,mw,_,m.previous mq,rfl,rfl,rfl,?_⟩
  have ne : c.addr ≠ q.addr := by
    intro eq
    exact m.out.fresh (eq.symm ▸ (m.inventory st).2.1 q.addr
      (cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mq,List.mem_cons_self⟩)))
  change (if w.addr ∈ vs.map Loc.addr then some c.addr else w.shortcut) = some q.addr ↔ _
  split
  next yes => simp [ne,m.survivor st mq (st.mem_marked mw sub yes).1]
  exact Iff.rfl

open AdjacentRun
theorem AdjacentRun.Processed.inherited (p : Processed x h root d us dst g t gone)
    (lane : x.lane d = pre ++ us ++ tail) : InheritedMarks x dst := by
  rcases p.trace with ⟨_,_,rfl,_⟩|⟨cs,k,m,strip,install⟩
  · exact .refl _
  obtain ⟨_,fr,eq⟩ := strip.trace
  have first := (fr.deletion strip.removed eq).inherited fr.state
    (fun _ a => by simp [lane,a])
  rcases install.born with ⟨_,rfl,_⟩|⟨l,mid,r,c,_,span,_,model,rfl,_⟩
  · exact first
  exact first.trans (model.inherited strip.state (wiped_span lane span)) (fun _ => paint_points)

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
