module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBracket
public import DCH.Unified.Merger.TwoPhaseEngine.CursorHop
import Mathlib.Tactic

/-! Enumerate potential pins before the cache positions can become stale. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


/-- On the leftward walk, encountering a run from its far end requires
returning to its first marked vertex. This vertex may itself hold a pin. -/
inductive Advance (h : Heap) : Bool → Loc → Word → Prop
  | eastward {v : Loc} {next_ : Word} (jump : Wipe.Next h (.ptr v.addr) next_) : Advance h true v next_
  | first {v : Loc} (link : Field h v.addr 3 .nil) : Advance h false v .nil
  | clear {v : Loc} {j} (link : Field h v.addr 3 (.ptr j)) (plain : Field h j 7 .nil) :
      Advance h false v (.ptr j)
  | marked {v : Loc} {next_ : Word} {j k i p} (link : Field h v.addr 3 (.ptr j)) (tag : Field h j 7 (.ptr k))
      (entry : Field h k 8 (.ptr i)) (start : Field h i 6 (.ptr p)) (next : Field h p 1 next_) :
      Advance h false v next_

def Path (h : Heap) (east : Bool) (rows : List Loc) :=
  ∀ pre v post, rows = pre ++ v::post →
    Field h v.addr 2 (.ptr v.cache) ∧ Advance h east v (Ends.first post)

structure Links (x : Data) (d : Bool) (h : Heap) : Prop extends PinCourse.Physical x d h where
  endLeft : ∀ c ∈ x.cuts d, ∃ a b, DisjointCore.Bracket (x.lane d) c a b ∧ Field h c.addr 8 (.ptr a.cache)
  back : ∀ pre v raw, x.lane d = pre ++ v::raw → Field h v.addr 3 (Ends.first pre.reverse)

theorem Links.forward (l : Links x d h) (p : x.lane d = pre ++ v :: raw)
    (active : Enabled x v ∨ ¬scalarTag h v.addr) :
    Advance h true v (Ends.first (raw.filter (visible x))) := by
  obtain ⟨step,_,info⟩ := l.loc _ _ _ p
  have sel := info.resolve_right fun hit => active.elim (fun en => l.exposed en hit.2)
    (fun clear => clear hit.1)
  cases tag : v.shortcut with
  | none =>
    rw [tag] at sel
    rw [←l.clear p tag]
    exact .eastward (.free sel step)
  | some i =>
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (l.valid _ (by simp [p]) _ tag)
    obtain ⟨a,b,br,exit⟩ := l.exits _ mc
    obtain ⟨mid,post,rfl,inside⟩ := interior p br tag
    rw [l.cross p tag inside br.neRight]
    rw [tag] at sel
    exact .eastward (.skip sel exit (l.cache _ br.right))

theorem Links.marked_left (l : Links x d h) (p : x.lane d = pre ++ v :: raw)
    (br : DisjointCore.Bracket (x.lane d) c a b) (tag : v.shortcut = some c.addr) :
    Field h a.addr 1 (Ends.first ((pre ++ [v]).filter (visible x)).reverse) := by
  induction pre using List.reverseRecOn generalizing raw v with
  | nil =>
    obtain ⟨_,ord,run⟩ := br.run.exists
    have low := ((run _ (by simp [p])).mp tag).1
    have mem := br.left
    rw [p,List.nil_append] at mem ord
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (lt_irrefl _ low).elim
    exact (low.not_ge ((List.pairwise_cons.mp ord).1 _ mem).le).elim
  | append_singleton pre u ih =>
    have eq : x.lane d = pre ++ u :: v :: raw := by simpa using p
    have pair : Consecutive (x.lane d) u v := ⟨_,_,eq⟩
    by_cases same : u.shortcut = some c.addr
    · have no : ¬ Enabled x v := by rw [l.previous pair,same,tag];simp
      simp only [List.filter_append,List.filter_cons_of_neg (show ¬visible x v = true from mt of_decide_eq_true no),
        List.filter_nil,List.append_nil]
      simpa only [List.filter_append] using ih eq same
    have en : Enabled x v := (l.previous pair).mpr (.inr (by rwa [tag]))
    have e := entry_left pair br ⟨by rwa [tag],tag⟩
    subst u
    rw [List.filter_append,List.filter_cons_of_pos (show visible x v = true from decide_eq_true en),List.filter_nil,
      List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact (l.loc _ _ _ eq).1

theorem Links.west (l : Links x d h) (p : x.lane d = pre ++ v :: raw)
    (active : Enabled x v ∨ ∀ u ∈ pre.getLast?, ¬scalarTag h u.addr) :
    Advance h false v (Ends.first (pre.filter (visible x)).reverse) := by
  have link := l.back _ _ _ p
  cases pre using List.reverseRecOn with
  | nil => exact .first link
  | append_singleton pre u =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at link
    have eq : x.lane d = pre ++ u::v::raw := by simpa using p
    have mark := (l.loc _ _ _ eq).2.2.resolve_right fun hit => active.elim
      (fun en => l.nearby en eq hit.2) (fun clear => clear u (by simp) hit.1)
    cases tag : u.shortcut with
    | none =>
      have en : visible x u = true := decide_eq_true (.inl tag : Enabled x u)
      rw [List.filter_append,List.filter_cons_of_pos en,List.filter_nil,
        List.reverse_append,List.reverse_singleton,List.singleton_append]
      rw [tag] at mark
      exact .clear link mark
    | some i =>
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (l.valid _ (by simp [eq]) _ tag)
      obtain ⟨a,b,br,start⟩ := l.endLeft _ mc
      rw [tag] at mark
      exact .marked link mark start (l.cache _ br.left) (l.marked_left eq br tag)

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
