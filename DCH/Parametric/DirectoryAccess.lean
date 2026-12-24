module

public import DCH.Parametric.MixedEpoch
public import DCH.Kinetic.LineMap

/-! Address stability of the primary directory. Real-key dictionary
lookups use the latest insertion address even when a rank carry has
moved its owner, or an earlier occurrence has already been deleted. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament IntervalTree Cslib.Algorithms.Lean
open scoped Classical

theorem head_install {σ ops rep φ C dep} (hs : Merger.Spec (σ:=σ) ops rep φ C) (s : Head rep dep) (g : ℕ)
    (p : Point) (z : Insertion rep dep) (raw : (s.insert hs g p).ret=some z) :
    z.address=s.directory.fresh ∧ z.head.directory.fresh=z.address+1 ∧
    ∀ i,z.head.directory.lineAt i=if i=z.address then some p else s.directory.lineAt i := by
  unfold Head.insert at raw
  dsimp only at raw
  split at raw
  · contradiction
  · rename_i r free found
    obtain rfl := Option.some.inj raw
    exact ⟨rfl,(s.directory.install_spec _ _ _).1,s.directory.lineAt_install _ _ _⟩

theorem head_kill {σ ops rep φ C dep} (hs : Merger.Spec (σ:=σ) ops rep φ C) (s : Head rep dep)
    (own : s.Owned) (i : Address) (z : Deletion rep dep) (raw : (s.erase hs own i).ret=some z) :
    z.head.directory=s.directory.kill i := by
  unfold Head.erase at raw
  split at raw
  · contradiction
  · split at raw
    · obtain rfl := Option.some.inj raw; rfl
    · contradiction

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {j : ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}

abbrev Frame.read (f : Frame hs A j) := f.epoch.head.directory.lineAt

theorem Frame.visible (f : Frame hs A j) (p : Point) : p∈f.epoch.lines ↔ ∃ i,f.read i=some p :=
  f.epoch.shadow.mem_live_iff (BlockState.primary hs) f.epoch.valid p

theorem Frame.add_read (f : Frame hs A j) (p : Point) (large room fresh) :
    let z := f.add p large room fresh
    z.data.primary.address=f.epoch.head.directory.fresh ∧ z.after.epoch.head.directory.fresh=z.data.primary.address+1 ∧
    ∀ i,z.after.read i=if i=z.data.primary.address then some p else f.read i := by
  let z := f.add p large room fresh
  have origin := add_origin hs f.store (degree j) (rankBudget j) p z.data z.returned
  have heads := origin.2.1.trans (congrArg Store.head z.updated)
  change z.data.primary.head=z.after.epoch.head at heads
  have ⟨id,n,atI⟩ := head_install hs f.epoch.head (degree j) p z.data.primary origin.1
  rw [heads] at n atI
  exact ⟨id,n,atI⟩

theorem Frame.erase_read (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup alive big mon) :
    let z := f.erase i c lookup alive big mon
    z.after.epoch.head.directory.fresh=f.epoch.head.directory.fresh ∧
    ∀ k,z.after.read k=if k=i then none else f.read k := by
  let z := f.erase i c lookup alive big mon
  have origin := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned
  have heads := origin.2.1.trans (congrArg Store.head z.updated)
  change z.data.primary.head=z.after.epoch.head at heads
  have dir := head_kill hs f.epoch.head f.epoch.valid.2.2 i z.data.primary origin.1
  rw [heads] at dir
  exact ⟨dir ▸ rfl,fun k => by change z.after.epoch.head.directory.lineAt k=_; rw [dir,Directory.lineAt_kill]⟩

end DCH.Parametric.Outer.Catalog
