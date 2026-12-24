module

public import DCH.Merger.Machine.BridgeInitialize
public import DCH.Merger.Machine.RemovalLayout

/-! The first line of Replace. The public locator determines both pairs
of neighbors, including null endpoints and occurrences owned by both sources.
The list decompositions describe the values of five physical reads. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation
open SharedHandle.Alignment BridgeCode
open scoped Classical

/-- Permanent source fields read by Replace; the two source lists are proof indices. -/
structure SourceLinks (h : Storage) (I : Inputs) (loc : Point → ℕ) (src : Bool → List Cell) : Prop where
  points : ∀ d, (src d).map Cell.point = I.side d
  owner : ∀ d q, q ∈ src d → read h (loc q.point) (SharedHandle.side d) = some (.ptr q.addr)
  adjacent : ∀ d pre q post, src d = pre ++ q :: post →
    read h q.addr 8 = some (word pre.getLast?) ∧ read h q.addr 1 = some (word post.head?)

theorem sources_of_ready {m I dir l r A B es} (state : Ready m I dir l r A B es) :
    SourceLinks m.heap I (locate es) (fun d => if d then B else A) := by
  refine ⟨fun d => ?_, ?_, ?_⟩
  · cases d <;> first | exact state.left | exact state.right
  · intro d q hq
    obtain ⟨e, he, oc, _, atHandle⟩ := state.members hq
    obtain ⟨_, valid⟩ := (state.refs e he).1
    simpa [atHandle, oc, ptr] using valid.shell d
  · intro d pre q post cut
    have thr : Thread m.heap (headers l r d) (if d then B else A) := by
      cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
    rw [cut] at thr
    exact ⟨(Position.fromThread thr).before, (Position.fromThread thr).after_⟩

/-- Creation writes the public links into handle fields; source cells have distinct addresses. -/
theorem sources_initialized {m I dir l r A B es} (state : Ready m I dir l r A B es) :
    SourceLinks (publicFields m.heap I (locate es)) I (locate es) (fun d => if d then B else A) := by
  let loc := locate es
  have s := sources_of_ready state
  have frame (a : ℕ) (f : Fin 9) (outside : a ∉ I.visible.map loc ∨ f ≠ 1) (f₂ : f ≠ 2)
      (f₅ : f ≠ 5) (f₆ : f ≠ 6) :
      read (publicFields m.heap I loc) a f = read m.heap a f := by
    exact (mark_frame _ _ _ _ _ _ _ (.inr f₅)).trans
      (stitch_frame _ _ _ _ _ _ (fun hf => by simpa using outside.resolve_right (not_not.mpr hf))
        (fun hf => (f₆ hf).elim) (fun hf => (f₂ hf).elim))
  refine ⟨s.points, ?_, ?_⟩
  · intro d q hq
    rw [show read (publicFields m.heap I (locate es)) (loc q.point) (SharedHandle.side d) =
        read m.heap (loc q.point) (SharedHandle.side d) from
      frame _ _ (.inr (by cases d <;> decide)) (by cases d <;> decide)
        (by cases d <;> decide) (by cases d <;> decide)]
    exact s.owner d q hq
  · intro d pre q post cut
    have mem : q ∈ (if d then B else A) := cut ▸ List.mem_append_right _ List.mem_cons_self
    have both : q ∈ A ++ B := by cases d <;> first | exact List.mem_append_left _ mem | exact List.mem_append_right _ mem
    have outside : q.addr ∉ I.visible.map loc := by
      intro hit
      obtain ⟨p, hp, same⟩ := List.mem_map.mp hit
      have sideMem : ∃ b, p ∈ I.side b := by
        rcases Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hp)) with h | h
        · exact ⟨false, List.mem_toFinset.mp h⟩
        · exact ⟨true, List.mem_toFinset.mp h⟩
      obtain ⟨b, hb⟩ := sideMem
      obtain ⟨v, hv, rfl⟩ := state.find hb
      obtain ⟨e, he, _, _, where_⟩ := state.members hv
      have handle : loc v.point ∈ es.map Item.addr := by change locate es v.point ∈ _; rw [where_]; exact List.mem_map_of_mem he
      exact state.separate (same ▸ handle) (List.mem_map_of_mem both)
    obtain ⟨back, next⟩ := s.adjacent d pre q post cut
    exact ⟨(frame _ _ (.inr (by decide)) (by decide) (by decide) (by decide)).trans back,
      (frame _ _ (.inl outside) (by decide) (by decide) (by decide)).trans next⟩

/-- Save the replacement packet, fetch the public guards, follow the locator
to the selected occurrence, and fetch that occurrence's two adjacent shells. -/
def neighbors (d : Bool) : Code :=
  .seq (assign (.copy 1 29)) (.seq saveGuards
    (.seq (load 0 (SharedHandle.side d) 0) (.seq (load 0 8 7) (load 0 1 8))))

structure Guards (src : List Cell) (vis : List Point) (p : Point) where
  old : Cell
  before : List Cell
  after_ : List Cell
  left : List Point
  right : List Point
  point : old.point = p
  source : src = before ++ old :: after_
  publicCut : vis = left ++ p :: right

theorem neighbors_runs {s : Mem} {I loc src d p L}
    (sources : SourceLinks s.heap I loc src) (publicChain : Doubly s.heap (I.visible.map loc))
    (legal : LegalReplace I d p L) (pivot : s.reg 0 = .ptr (loc p)) :
    ∃ (g : Guards (src d) I.visible p) (t : Mem),
      ((neighbors d).code 5).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr g.old.addr ∧ t.reg 1 = name (g.left.map loc).getLast? ∧
      t.reg 3 = name (g.right.map loc).head? ∧ t.reg 7 = word g.before.getLast? ∧
      t.reg 8 = word g.after_.head? ∧ t.reg 29 = s.reg 1 := by
  obtain ⟨old, mem, hp⟩ := List.mem_map.mp ((sources.points d) ▸ legal.present)
  obtain ⟨pre, post, cut⟩ := List.append_of_mem mem
  obtain ⟨left, right, vis⟩ := List.append_of_mem legal.exposed
  let g : Guards (src d) I.visible p := ⟨old, pre, post, left, right, hp, cut, vis⟩
  let a := s.put 29 (s.reg 1)
  let b := (a.put 1 (name (left.map loc).getLast?)).put 3 (name (right.map loc).head?)
  let c := b.put 0 (.ptr old.addr)
  let t := (c.put 7 (word pre.getLast?)).put 8 (word post.head?)
  have chain : Doubly a.heap (left.map loc ++ loc p :: right.map loc) := by
    change Doubly s.heap _
    simpa [vis] using publicChain
  have save : saveGuards.exec a = some b := saveGuards_exec chain pivot
  have head := read_exec (s := b) (d := 0) (b := 0) (show b.reg 0 = .ptr (loc old.point) by change s.reg 0 = _; simpa [hp] using pivot)
    (sources.owner d old mem)
  obtain ⟨x, y⟩ := sources.adjacent d pre old post cut
  have prev := read_exec (s := c) (d := 7) (b := 0) (show c.reg 0 = .ptr old.addr from rfl) x
  have next := read_exec (s := c.put 7 (word pre.getLast?)) (b := 0) (d := 8)
    (show (c.put 7 (word pre.getLast?)).reg 0 = .ptr old.addr from rfl) y
  have run : (neighbors d).exec s = some t := by
    simp only [neighbors, Script.exec, assign, Atom.exec, Assignment.eval, Option.bind_some]
    change (saveGuards.exec a).bind _ = _
    simp only [save, Option.bind_some, head, prev, next, c, t] at *
  exact ⟨g,t,((neighbors d).sound 5 run).1,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Merger.Physical.PaperReplace
