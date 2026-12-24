module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentSuffix
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Cleanup Fusion
open scoped Classical

variable {s t : State} {c : Contact} {v : Loc} {i j k n : ℕ}
    {g f : Heap} {w : Word} {d : BoundRec} {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {mode : BandJob → HeldSegment S D tab → Prop}
    {rel : SiteBand S T H → SiteData → Prop} {raw : List (SiteBand S T H)}
    {zs : List SiteData} {blocks : List (HeldSegment S D tab)}

theorem Fragment.prefix_stack (a : Fragment s t false c v i j k n)
    (bar : Barrier s.heap (saved s (arg 3))) (x : ℝ) (e : EdgeEquality S T H)
    (tail : CoalescingStack mode f rel s.heap (saved s (arg 3)) raw.reverse zs blocks) :
    CoalescingStack mode f rel t.heap (saved t (arg 3))
      (raw ++ [SiteBand.reversed (.cut x) (.equality e)]).reverse zs blocks := by
  rw [List.reverse_append,List.reverse_singleton]
  exact .skip tail (a.flush bar x e)

/-- Commit the suffix *after* the ordinary residual. The first row read by
the right-to-left scan is now the equality-to-cut header. -/
theorem Deferred.suffix_stack (a : Deferred s g d k n w) (zero : saved s (arg 9) = .nil)
    (done : s.reg (port 0) = w) (own : isolated d .nil) {h : Heap}
    (part : Split g (descriptor d .nil) h) (e : EdgeEquality S T H) (x : ℝ)
    (tail : CoalescingStack mode f rel h (saved s (arg 3)) raw.reverse zs blocks) :
    ∃ t, commit.Runs s t 9 s.size ∧ t.reg (port 0) = w ∧ saved t (arg 2) = .nil ∧
      CoalescingStack mode f rel t.heap (saved t (arg 3))
        (raw ++ [SiteBand.reversed (.equality e) (.cut x)]).reverse zs blocks ∧
      ∃ u, packBody.Runs t u 384 t.size ∧ Hardware.Audited packBody t u 384 t.size ∧
        u.heap = h ∧ saved u (arg 3) = saved s (arg 3) ∧ saved u (cell 25) = saved t (cell 25) := by
  obtain ⟨t,go,head,nil,z,batch⟩ := a.orphan zero done own part e x
  obtain ⟨_,u,scan,hp,cur,jobs,_⟩ := batch.run rfl rfl z
  rw [List.reverse_append,List.reverse_singleton]
  exact ⟨t,go,head,nil,.skip tail batch,u,scan,Hardware.audited scan,hp,cur,jobs⟩

/-- The left equality is stored in the older suffix. Only its header
survives as a job. Both cuts and the new prefix header are released. -/
theorem Fragment.paired_stack (a : Fragment s t false c v i j k n)
    {job : BandJob} {block : HeldSegment S D tab}
    (cuts : List (ℝ × ℝ)) (x y : ℝ) (e r : EdgeEquality S T H)
    (more : PendingRows (reverseEnd c false v i j) (endRows s.heap c false v i j)
      (saved s (arg 3)) cuts.length g w (some job))
    (tail : CoalescingStack mode f rel g w raw.reverse zs blocks)
    (ready : mode job block) (ends : Seeding.columns block = (e.point.1,r.point.1))
    (zero : saved t (arg 9) = .nil) :
    CoalescingStack mode f rel t.heap (saved t (arg 3))
      (raw ++ [SiteBand.reversed (.equality e) (.cut y)] ++ (cutBands cuts).reverse ++
        [SiteBand.reversed (.cut x) (.equality r)]).reverse zs (block::blocks) ∧
    ∃ u, packBody.Runs t u (384*(cuts.length+2)) t.size ∧
      Hardware.Audited packBody t u (384*(cuts.length+2)) t.size ∧
      u.heap = g.insert job.addr (job.packed w (saved t (cell 25))) ∧
      saved u (arg 3) = w ∧ saved u (cell 25) = .ptr job.addr := by
  have batch := a.join cuts x y e r more
  obtain ⟨_,u,scan,hp,cur,jobs,_⟩ := batch.run rfl rfl zero
  simp only [List.length_cons,List.length_append,List.length_nil,cutBands,List.length_map] at scan
  refine ⟨?_,u,scan,Hardware.audited scan,hp,cur,jobs⟩
  simpa only [List.reverse_append,List.reverse_singleton,List.reverse_reverse,List.append_assoc,
    List.reverse_cons,List.cons_append,List.reverse_nil,List.nil_append] using CoalescingStack.pair tail batch ready ends

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
