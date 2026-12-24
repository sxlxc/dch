module

public import DCH.Merger.ClippedPacketFingers
import Mathlib.Tactic

/-! The output of one local shortcut update is a valid marked and
fingered input for a subsequent replacement of any attached occurrence.
The registry keeps one entry per replacement vertex and retained guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

structure Navigation (S T : Finset Point) (H : Finset Shortcut) (marks : List MarkedVertex)
    (entries : List (Point × ClipFinger)) : Prop where
  geometry : Rep S T H marks
  finger : ∀p f,(p,f)∈entries → Names (discretize T H) p f

theorem publish_navigation {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r)
    (prior : Reestablish.Cursor (UpperChain (discretize V H)) c.center.p.1) :
    let changed := apply c L
    let batch := attach c L prior.before prior.after l.1 r.1
    Navigation S U (retain H changed.discard) changed.chain batch.values ∧
      batch.values.map Prod.fst=(c.view L).patch ∧ changed.visits+batch.work≤115*(L.length+2)+57 := by
  have call := apply_correct c L rep edit shrinks
  obtain ⟨same,hits,time⟩ := attach_correct c L rep edit shrinks left right prior
  have eq : UpperChain (discretize U (retain H (apply c L).discard))=UpperChain (discretize U H) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,call.2.2.1])
  have names (p f) (m : (p,f)∈(attach c L prior.before prior.after l.1 r.1).values) :
      Names (discretize U (retain H (apply c L).discard)) p f := by
    obtain ⟨k,a,b⟩ := hits p f m
    exact ⟨⟨k.before,k.after,eq.trans k.repr,k.lower,k.upper⟩,a,b⟩
  have applyCost := call.2.2.2.2.2.1
  exact ⟨⟨call.1,names⟩,same,by omega⟩

/-- The next occurrence consumes its published finger and renews the
same representation. Its update incurs an additive charge independent
of the length of previous calls and of the full clipped hull. -/
theorem Navigation.next {S V U H marks entries} (state : Navigation S V H marks entries)
    (c : Cursor) (L : List Point) (at_ : c.chain=marks) (f : ClipFinger) (entry : (c.center.p,f)∈entries)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r) :
    let changed := apply c L
    let batch := attach c L f.before f.after l.1 r.1
    Navigation S U (retain H changed.discard) changed.chain batch.values ∧
      batch.values.map Prod.fst=(c.view L).patch ∧ changed.visits+batch.work≤115*(L.length+2)+57 := by
  obtain ⟨prior,low,high⟩ := state.finger _ _ entry
  simpa only [low,high] using publish_navigation c L (at_ ▸ state.geometry) edit shrinks left right prior

end DCH.Merger.ApplyShortcuts
