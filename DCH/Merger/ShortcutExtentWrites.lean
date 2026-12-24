module

public import DCH.Merger.ShortcutExtentRepair
import Mathlib.Tactic

/-! Sparse writes to the addressed records of the original shortcut index.
A vertex's stored strict owner identifies the shortcut record. The flattened
ordered thread is a specification of the heap after the writes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ShortcutExtentRepair
open Set Overlay SpliceView CreateShortcuts
open scoped Classical

structure Write where
  key : Shortcut
  value : Option CutGuard

def emit (v : SpliceView) (drop : Option Shortcut) (read : Shortcut → CutGuard) (k : Shortcut) : Write :=
  ⟨k, if drop=some k then none else refresh v (read k)⟩

def writes {v : SpliceView} (a : AnchorOwners v) (read : Shortcut → CutGuard) :=
  a.candidates.map (emit v a.retire read)

def after (s : List Write) (g : CutGuard) :=
  ((s.find? fun w => decide (w.key=g.cut)).map Write.value).getD (some g)

/-- The cost counts owner and extent reads, edge and interval inspections and
writing the addressed entry. Each pass over the replacement edges is included. -/
def visits (v : SpliceView) (drop : Option Shortcut) (read : Shortcut → CutGuard) (keys : List Shortcut) :=
  3 + (keys.map fun k => if drop=some k then 2 else 4+2*(intervals v (read k)).length).sum

private theorem found (v : SpliceView) (drop : Option Shortcut) (read : Shortcut → CutGuard)
    (keys : List Shortcut) (g : CutGuard) :
    after (keys.map (emit v drop read)) g =
      if g.cut∈keys then (emit v drop read g.cut).value else some g := by
  induction keys with
  | nil => simp [after]
  | cons h t ih =>
    by_cases same : h=g.cut
    · subst h;simp [after,emit]
    · simpa [after,emit,same,Ne.symm same] using ih

private theorem visits_le (v : SpliceView) (drop : Option Shortcut) (read : Shortcut → CutGuard)
    (keys : List Shortcut) : visits v drop read keys ≤ 3+keys.length*(2*v.fresh.length+12) := by
  induction keys with
  | nil => simp [visits]
  | cons h t ih =>
    simp only [visits,List.map_cons,List.sum_cons] at ih ⊢
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    have := range_count v (read h)
    split <;> omega

/-- Reading a shortcut handle points to its stored record. The row identity is
unique even if multiple neighboring vertices hold the same handle. -/
def Addressed (G : List CutGuard) (read : Shortcut → CutGuard) := ∀g∈G,read g.cut=g

/-- A shortcut handle reads the same stable slot after the addressed
writes. Removed keys have no surviving mark or extent in the index. -/
def advanceRead (jobs : List Write) (read : Shortcut→CutGuard) (k : Shortcut) : CutGuard :=
  ((after jobs (read k)).getD (read k))

theorem publish_addressed {S T U H G} (c : ApplyShortcuts.Cursor) (L : List Point)
    (rep : ApplyShortcuts.Rep S T H c.chain) (old : Extents T H G)
    (read : Shortcut → CutGuard) (handles : Addressed G read)
    (edit : (c.view L).Valid T U) (shrink : upperClosure U⊆upperClosure T) :
    let a := c.owners L
    let jobs := writes a read
    Extents U (retain H a.retire) (G.filterMap (after jobs)) ∧ jobs.length≤3 ∧
      visits (c.view L) a.retire read a.candidates≤6*L.length+39 ∧
      Addressed (G.filterMap (after jobs)) (advanceRead jobs read) := by
  let v := c.view L
  let a := c.owners L
  let jobs := writes a read
  let K := retain H a.retire
  let next := after jobs
  have assoc := c.correct L rep
  have kept := a.active_after edit assoc rep.effective
  have get (g : CutGuard) : next g = if g.cut∈a.candidates then (emit v a.retire read g.cut).value else some g :=
    found v a.retire read a.candidates g
  have proof (g : CutGuard) (hg : g∈G) : match next g with
      | none => g.cut∉K
      | some n => n.cut=g.cut ∧ n.cut∈K ∧ n.cut.extent (upperClosure U)=Icc n.lo n.hi := by
    have hk := (old.members _).mpr ⟨g,hg,rfl⟩
    have before := old.geometry g hg
    rw [get];by_cases hit : g.cut∈a.candidates
    · simp only [hit,ite_true,emit,handles g hg]
      by_cases expired : a.retire=some g.cut
      · simp only [expired,ite_true];exact fun mem => (mem_retain.mp mem).2 expired
      · simp only [expired,ite_false]
        have live : g.cut∈K := mem_retain.mpr ⟨hk,expired⟩
        obtain ⟨n,e,cut,dom⟩ := refresh_live edit g before ((kept _).mp live).2
        rw [e];exact ⟨cut,cut ▸ live,dom⟩
    · simp only [hit,ite_false];refine ⟨trivial,?_,?_⟩
      · apply mem_retain.mpr;refine ⟨hk,fun gone => hit ?_⟩
        have cent := (Option.filter_eq_some_iff.mp gone).1
        exact List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr cent))
      · apply Eq.trans _ before
        apply Set.Subset.antisymm
        · intro x h;exact shrink h
        · intro x h;by_contra lost
          exact hit (candidate_of_loss a assoc edit g.cut hk (rep.effective _ hk) h lost)
  have info (g : CutGuard) (hg : g∈G) (n : CutGuard) (save : next g=some n) :
      n.cut=g.cut ∧ n.cut∈K ∧ n.cut.extent (upperClosure U)=Icc n.lo n.hi ∧ g.lo≤n.lo ∧ n.hi≤g.hi := by
    have spec := proof g hg;rw [save] at spec
    have inc : Icc n.lo n.hi⊆Icc g.lo g.hi := by
      rw [←old.geometry _ hg,←spec.2.2,spec.1];intro x h;exact shrink h
    exact ⟨spec.1,spec.2.1,spec.2.2,(inc ⟨le_rfl,n.width⟩).1,(inc ⟨n.width,le_rfl⟩).2⟩
  have bound := visits_le v a.retire read a.candidates
  have few := a.candidates_length
  have steps := Nat.mul_le_mul_right (2*v.fresh.length+12) few
  change Extents U K (G.filterMap next) ∧ jobs.length≤3 ∧ visits v a.retire read a.candidates≤_ ∧ _
  refine ⟨⟨?_,?_,?_⟩,by simpa [jobs,writes] using few,?_,?_⟩
  · apply List.pairwise_filterMap.mpr
    apply old.order.imp_of_mem
    intro g h pg ph lt n gn m hm
    exact ((info g pg n gn).2.2.2.2.trans_lt lt).trans_le (info h ph m hm).2.2.2.1
  · intro k;constructor
    · intro hk
      obtain ⟨g,hg,rfl⟩ := (old.members _).mp (mem_retain.mp hk).1
      cases eq : next g with
      | none => have bad := proof g hg;rw [eq] at bad;exact (bad hk).elim
      | some n => exact ⟨n,List.mem_filterMap.mpr ⟨g,hg,eq⟩,(info g hg n eq).1⟩
    · rintro ⟨n,hn,rfl⟩;obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp hn
      exact (info g hg n eq).2.1
  · intro n hn;obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp hn;exact (info g hg n eq).2.2.1
  · change visits v a.retire read a.candidates≤6*v.fresh.length+39
    omega

  · intro n hn
    obtain ⟨g,mg,saved⟩ := List.mem_filterMap.mp hn
    have key := (info g mg n saved).1
    change ((next (read n.cut)).getD (read n.cut))=n
    change next g=some n at saved
    rw [key,handles _ mg,saved];rfl

theorem publish {S T U H G} (c : ApplyShortcuts.Cursor) (L : List Point)
    (rep : ApplyShortcuts.Rep S T H c.chain) (old : Extents T H G)
    (read : Shortcut → CutGuard) (handles : Addressed G read)
    (edit : (c.view L).Valid T U) (shrink : upperClosure U⊆upperClosure T) :
    let a := c.owners L
    let jobs := writes a read
    Extents U (retain H a.retire) (G.filterMap (after jobs)) ∧ jobs.length≤3 ∧
      visits (c.view L) a.retire read a.candidates≤6*L.length+39 := by
  have updated := publish_addressed c L rep old read handles edit shrink
  exact ⟨updated.1,updated.2.1,updated.2.2.1⟩

end DCH.Merger.ShortcutExtentRepair
