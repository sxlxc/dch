module

public import DCH.Hull.ChartBucketHome
import Mathlib.Tactic

/-! One line edit adds at most one exception before cleanup. Its old
resident is the only possible new violation of the density invariant. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys (Placement)
open IntervalTree.Registry (populations fixed extra dense_iff)
open scoped Classical

abbrev Request := Option IntervalTree.Sentinels.Symbolic.Target

def packet (c : Config) (d : Request) : Option Placement :=
  (d.map IntervalTree.Sentinels.Symbolic.Target.placement).map (Placement.named c.tag)

def dest (d : Request) : Option ℕ :=
  (d.map IntervalTree.Sentinels.Symbolic.Target.placement).map IntervalTree.Sentinels.Symbolic.Placement.node

def changed (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :=
  adjusted c epoch i (packet c d)

def reassigned (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :=
  home (changed c epoch i d) i (dest d)

def revised (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :=
  tidied c (reassigned c epoch i d) (epoch.db.links.actual.owner i)

def bounds (epoch : Epoch) (i : ℕ) (d : Request) : IntervalTree.Sentinels.Symbolic.Bounds :=
  fun j => if j=i then d.elim (.zero,.zero) IntervalTree.Sentinels.Symbolic.Target.chunk else epoch.bounds j

def written (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) : Epoch :=
  {revised c epoch i d with bounds := bounds epoch i d}

theorem written_eq (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :
    written c epoch i d = (IntervalTree.Sentinels.Symbolic.write baseHeap.toVerticalHeap c.point
      (IntervalTree.Sentinels.Symbolic.powers c.tag) epoch i d).ret.data := by
  unfold written revised reassigned changed packet adjusted
  rw [IntervalTree.Sentinels.Symbolic.RecordKeys.adjust_named]
  rfl

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {i : ℕ} {d : Request}

theorem At.packet_args {s : Full} (ok : Inputs c epoch i s (packet c d)) :
    Registry.Native.Room c.registry (dest d) ∧
    s.reg (IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRoute.port 1)=Registry.Native.page c.registry (dest d) := by
  cases d with
  | none => exact ⟨by simp [dest,Registry.Native.Room],ok⟩
  | some v =>
    obtain ⟨ptr,head,_⟩ := ok
    refine ⟨?_,ptr⟩
    intro u hu
    cases Option.some.inj hu
    exact head

theorem At.adjusted_owners (old : At c h m epoch) (i : ℕ) (z : Option Placement) :
    let after_ := adjusted c epoch i z
    after_.db.links.canonical=epoch.db.links.canonical ∧
      (after_.db.links.actual.owner=epoch.db.links.actual.owner ∨
       after_.db.links.actual.owner=Function.update epoch.db.links.actual.owner i (z.map Placement.node)) := by
  dsimp only
  rw [← effect_output]
  cases z with
  | none => exact ⟨rfl,.inl rfl⟩
  | some z =>
    simp only [effect,Option.map_some]
    cases own : epoch.db.links.actual.owner i with
    | none =>
      have facts := BucketMemory.place_ok _ _ _ old.valid i own (some z.node)
      exact ⟨facts.2.1,.inr facts.2.2.1⟩
    | some u =>
      simp only [decideChange]
      cases fits c epoch u z with
      | true => exact ⟨rfl,.inl rfl⟩
      | false =>
        have facts := BucketMemory.erase_ok _ _ _ old.valid old.distinct i
        have place_ := BucketMemory.place_ok _ _ _ facts.1 i (old.removed_fresh own).1 (some z.node)
        have rule := place_.2.2.1
        rw [facts.2.2.2.1,Function.update_idem] at rule
        exact ⟨place_.2.1.trans facts.2.2.1,.inr rule⟩

structure Revision (epoch next : Epoch) (i : ℕ) (d : Request) : Prop where
  valid : next.db.links.Valid
  canonical : next.db.links.canonical.owner=Function.update epoch.db.links.canonical.owner i (dest d)
  actual : next.db.links.actual.owner=epoch.db.links.actual.owner ∨
    next.db.links.actual.owner=Function.update epoch.db.links.actual.owner i (dest d)

theorem At.revision (old : At c h m epoch) (mid : At c k b (changed c epoch i d)) :
    Revision epoch (reassigned c epoch i d) i d := by
  have facts := BucketMemory.editHome_ok _ _ _ mid.valid i (dest d)
  have field : (packet c d).map Placement.node=dest d := by cases d <;> rfl
  have ⟨home_,where_⟩ := old.adjusted_owners i (packet c d)
  rw [field] at where_
  exact ⟨facts.1.1,facts.2.2.1.trans (congrArg (fun x => Function.update x.owner i (dest d)) home_),where_⟩

variable {next : Epoch}

theorem Revision.bad (rev : Revision epoch next i d) (ok : epoch.db.links.Valid) (c : Config) :
    BucketMemory.bad c.heads next.db.links≤BucketMemory.bad c.heads epoch.db.links+1 := by
  apply BucketMemory.extra_step ok rev.valid i
  · intro j diff
    rcases rev.actual with same | same <;> simp [same,diff]
  · intro j diff
    rw [rev.canonical,Function.update_of_ne diff]

theorem Revision.dense (rev : Revision epoch next i d) (ok : epoch.db.links.Valid)
    (u : ℕ) (away : epoch.db.links.actual.owner i≠some u) (clean : ¬epoch.db.links.dirty u) :
    ¬next.db.links.dirty u := by
  have old := populations ok u
  have new := populations rev.valid u
  have a : Registry.extra next.db.links u ⊆ Registry.extra epoch.db.links u := by
    intro j hj
    obtain ⟨live,wrong⟩ := (new.2.2.1 j).mp hj
    rw [rev.canonical] at wrong
    by_cases diff : j=i
    · subst j
      rw [Function.update_self] at wrong
      rcases rev.actual with same|same
      · exact (away (same ▸ live)).elim
      · rw [same,Function.update_self] at live
        exact (wrong live).elim
    rw [Function.update_of_ne diff] at wrong
    apply (old.2.2.1 j).mpr
    refine ⟨?_,wrong⟩
    rcases rev.actual with same|same <;> simpa [same,diff] using live
  have b : fixed epoch.db.links u ⊆ fixed next.db.links u := by
    intro j hj
    obtain ⟨live,home_⟩ := (old.2.2.2.1 j).mp hj
    have diff : j≠i := fun eq => away (eq ▸ live)
    apply (new.2.2.2.1 j).mpr
    rcases rev.actual with same|same <;> simp [rev.canonical,same,diff,live,home_]
  exact (dense_iff rev.valid u).mpr ((Finset.card_le_card a).trans
    (((dense_iff ok u).mp clean).trans (Finset.card_le_card b)))

theorem At.restored (old : At c h m epoch) (mid : At c k b (changed c epoch i d)) :
    let out := written c epoch i d
    out.db.links.canonical.owner=Function.update epoch.db.links.canonical.owner i (dest d) ∧
    ((∀u,¬epoch.db.links.dirty u) → ∀u,¬out.db.links.dirty u) := by
  have rev := old.revision mid
  unfold written revised
  cases eq : epoch.db.links.actual.owner i with
  | none => exact ⟨rev.canonical,fun dense u => rev.dense old.valid.1 u (by simp [eq]) (dense u)⟩
  | some u =>
    have valid := (BucketMemory.editHome_ok _ _ _ mid.valid i (dest d)).1
    have facts := BucketMemory.repair_ok _ _ _ valid u
    refine ⟨(congrArg Incidence.Fields.owner facts.2.1).trans rev.canonical,?_⟩
    intro dense j
    apply facts.2.2.2.1 j
    by_cases diff : j=u
    · exact .inl diff
    · exact .inr (rev.dense old.valid.1 j (by simp [eq,Ne.symm diff]) (dense j))

end DCH.Primal.Physical.ChartIndex.Buckets
