module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalArchive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

variable {s u v : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs : List SiteData} {f h : Heap} {a : Phase.Queue} {w : Word}

theorem Fusion.Retained.lookup (out : Retained f .nil h w xs) (i : ℕ) :
    (i ∈ h ↔ i ∈ xs.map SiteData.addr ∨ i ∈ f) ∧
    (i ∉ xs.map SiteData.addr → h.lookup i = f.lookup i) := by
  induction out with
  | nil => simp
  | @cons g u xs z p _ _ _ ih =>
    simp only [Finmap.mem_insert,List.map_cons,List.mem_cons,ih.1,or_assoc,not_or,true_and]
    exact fun m => (Finmap.lookup_insert_of_ne _ m.1).trans (ih.2 m.2)

theorem Phase.Linked.addresses (rows : Linked h xs) (i : ℕ) (m : i ∈ xs.map SiteData.addr) :
    i ∈ h := by
  induction rows with
  | nil => simp at m
  | cons row _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.mem_of_lookup_eq_some row
    exact ih m

theorem Phase.ArchiveState.retained (arc : ArchiveState s u xs a)
    (rest : ∀ i ∉ a.done.map SiteData.addr, f.lookup i = u.heap.lookup i)
    (chain : Retained f .nil h w a.done.reverse) :
    h.keys = s.heap.keys ∧ ∀ i ∉ a.done.flatMap SiteData.ids, h.lookup i = s.heap.lookup i := by
  have keys : h.keys = u.heap.keys := by
    ext i
    rw [Finmap.mem_keys,Finmap.mem_keys,(chain.lookup i).1,List.map_reverse,List.mem_reverse]
    by_cases m : i ∈ a.done.map SiteData.addr
    · exact iff_of_true (.inl m) (arc.stored.addresses _ m)
    rw [or_iff_right m,Finmap.mem_iff,Finmap.mem_iff,rest _ m]
  refine ⟨keys.trans arc.keys,?_⟩
  intro i m
  have off : i ∉ a.done.map SiteData.addr := by
    intro bad
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp bad
    exact m (List.mem_flatMap.mpr ⟨z,mem,by simp [ids_eq]⟩)
  rw [(chain.lookup i).2 (by rwa [List.map_reverse,List.mem_reverse]),rest _ off]
  cases e : s.heap.lookup i with
  | some r => exact arc.frame i m r e
  | none =>
    by_contra bad
    have mem := Finmap.mem_keys.mpr (Finmap.mem_iff.mpr (Option.ne_none_iff_exists'.mp bad))
    rw [arc.keys,Finmap.mem_keys,Finmap.mem_iff] at mem
    simp [e] at mem

theorem phaseOne_to_fuse_terminals (input : OpenedFrame s d J G old xs)
    (nil : saved s (Emit.source 2) = .nil)
    (cells : ∀ z ∈ xs, action z = .terminal ∧ z.inner = [])
    {k : ℕ} (first : PhaseResult s u xs a 0 0 k) :
    a.done.reverse = xs.map Phase.sealEmpty ∧
    ∃ f, Mixed f u.heap (front (a.done.map SiteData.addr)) a.done [] a.done ∧
      ∀ g w, Retained f .nil g w a.done.reverse →
        g.keys = s.heap.keys ∧ ∀ i ∉ a.done.flatMap SiteData.ids, g.lookup i = s.heap.lookup i := by
  have arc := (input.terminal_queue nil cells).archive input.initial
    (fun z m => ⟨((input.sites z m).empty_root (cells z m).2).2,(input.sites z m).lines⟩) first.visited
  obtain ⟨f,rows,rest⟩ := arc.stored.layout (List.nodup_append.mp arc.distinct).1
  exact ⟨by simpa [first.empty] using arc.order,f,rows,fun _ _ ret => arc.retained rest ret⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
