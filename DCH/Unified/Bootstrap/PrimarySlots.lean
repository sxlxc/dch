module

public import DCH.Machine.Until
public import DCH.Unified.Bootstrap.PrimaryCallList
public import DCH.Unified.PhysJoinDelete
public import DCH.Unified.Bootstrap.PrimaryChunkTree
public import DCH.Parametric.RecordKernel
public import DCH.Parametric.TaggedKernel
import Mathlib.Tactic

/-! Framed 12-field block operations. The barrier is private to a single call.
The caller may keep unrelated, even non-closed, rows outside the reachable heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryCatalog
open PointerMachine HeapFrame PrimaryTicket PrimaryCallList
open JoinDelete.Physical (Directory)
open scoped Classical

variable {R : ℕ} {M : PhysMerger}

/-- The closure condition is only on the reachable part of the store. -/
def CallSafe12 (s : Store (R + 1) 12) : Prop :=
  ∃ inner outer : Rows 12, s.heap = inner ∪ outer ∧ inner.Disjoint outer ∧
    (∀ r : Fin R, ∀ a, s.base.reg r = .ptr a → a ∈ inner.keys) ∧ Closed10 inner.keys inner

private def guardFrame (s : Store (R + 1) 12) (f : Rows 12) : Rows 10 :=
  (Barrier.projectN 2 f).insert (s.heap.keys.sup Nat.succ) (fun _ => .nil)

private def input (s : Store (R + 1) 12) : Store R 10 :=
  ⟨s.base.reg, guardFrame s s.heap⟩

private theorem freshRight {s : Store (R + 1) 12} {o f : Rows 12} (eq : s.heap = o ∪ f) :
    s.heap.keys.sup Nat.succ ∉ f.keys := by
  intro m
  apply fresh_notMem s.heap
  rw [eq] at m ⊢
  exact Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp m)))

private theorem guardSize {s : Store (R + 1) 12} {o f : Rows 12} (eq : s.heap = o ∪ f) :
    (guardFrame s f).keys.card = f.keys.card + 1 := by
  have keys : (guardFrame s f).keys = insert (s.heap.keys.sup Nat.succ) f.keys := by
    ext i
    simp only [guardFrame, Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]
    rw [← Finmap.mem_keys, Barrier.projectN_keys, Finmap.mem_keys]
  rw [keys, Finset.card_insert_of_notMem (freshRight eq)]

private theorem guardInput {s : Store (R + 1) 12} {o f : Rows 12} (eq : s.heap = o ∪ f)
    (dis : o.Disjoint f) :
    (input s).heap = Barrier.projectN 2 o ∪ guardFrame s f ∧
    (Barrier.projectN 2 o).Disjoint (guardFrame s f) := by
  have fresh : s.heap.keys.sup Nat.succ ∉ Barrier.projectN 2 o := by
    rw [← Finmap.mem_keys, Barrier.projectN_keys]
    exact freshRight (eq.trans (rows_union_comm dis))
  have sep := Barrier.projectN_disjoint 2 dis
  have sep' : (guardFrame s f).Disjoint (Barrier.projectN 2 o) :=
    rows_disjoint_insert_left (rows_disjoint_comm sep) fresh
  refine ⟨?_, rows_disjoint_comm sep'⟩
  change guardFrame s s.heap = _
  unfold guardFrame
  rw [show Barrier.projectN 2 s.heap = _ from (congrArg (Barrier.projectN 2) eq).trans
    (Barrier.projectN_union 2 o f), rows_union_comm sep, rows_insert_union fresh]
  exact rows_union_comm sep'

private theorem guardDir {s : Store (R + 1) 12} {o f : Rows 12} (eq : s.heap = o ∪ f)
    {d : Directory} {H : Finset Point} (h : DirStored10 d (Barrier.projectN 2 f) H) :
    DirStored10 d (guardFrame s f) H := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨r, rd, h0, h1⟩ := h.1 p hp
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [Barrier.projectN_keys] at m
  have ne : d.base p ≠ s.heap.keys.sup Nat.succ := fun e => freshRight eq (e ▸ m)
  exact ⟨r, by rw [guardFrame, Finmap.lookup_insert_of_ne _ ne, rd], h0, h1⟩

/-- Lift the block footprint separately from the frame. The latter is returned
literally, including both fields beyond the ten visible to the callee. -/
private theorem liftBlock {P : Routine R 10} {s : Store (R + 1) 12} {o f : Rows 12}
    (safe : CallSafe12 s) (eq : s.heap = o ∪ f) (dis : o.Disjoint f)
    {u : Store R 10} {k n : ℕ} (run : P.Runs (input s) u k n)
    {new : Rows 10} (out : u.heap = new ∪ guardFrame s f) (sep : new.Disjoint (guardFrame s f)) :
    let e := Barrier.extraN 2 s.heap
    ∃ t, (Barrier.widen P 2).Runs s t (k + 4) (max (s.size + 1) n) ∧
      t.base.reg = u.reg ∧ t.heap = RecordFields.heap e new ∪ f ∧
      (RecordFields.heap e new).Disjoint f := by
  intro e
  obtain ⟨inner, outer, split, hd, regs, closed⟩ := safe
  obtain ⟨step, _⟩ := Barrier.widen_framed P 2 s split hd regs closed run
  have gf : RecordFields.heap e (Barrier.projectN 2 f) = f := heap_frame_eq eq dis
  have sep0 : new.Disjoint (Barrier.projectN 2 f) :=
    fun i hi hf => sep i hi (Finmap.mem_insert.mpr (.inr hf))
  have sep12 := heap_disjoint_extra e sep0
  rw [gf] at sep12
  refine ⟨_, step, ?_, ?_, sep12⟩
  · funext i; simp [Store.base, Store.extend]
  · apply Finmap.ext_lookup
    intro i
    by_cases ne : i = s.heap.keys.sup Nat.succ
    · subst i
      have hn : s.heap.keys.sup Nat.succ ∉ RecordFields.heap e new := by
        rw [← Finmap.mem_keys, RecordFields.keys, Finmap.mem_keys]
        exact fun m => sep _ m (Finmap.mem_insert.mpr (.inl rfl))
      have nf : s.heap.keys.sup Nat.succ ∉ f := fun m => freshRight eq (Finmap.mem_keys.mpr m)
      rw [Finmap.lookup_erase, Finmap.lookup_union_right hn, Finmap.lookup_eq_none.mpr nf]
    · rw [Finmap.lookup_erase_ne ne, out, heap_union_extra]
      by_cases mem : i ∈ RecordFields.heap e new
      · rw [Finmap.lookup_union_left mem, Finmap.lookup_union_left mem]
      · rw [Finmap.lookup_union_right mem, Finmap.lookup_union_right mem, RecordFields.lookup,
          guardFrame, Finmap.lookup_insert_of_ne _ ne]
        exact (RecordFields.lookup e (Barrier.projectN 2 f) i).symm.trans (congrArg (Finmap.lookup i) gf)

variable (J : PhysJoinDelete M)

def makeSet12 := Barrier.widen J.makeSet 2
def join12 := Barrier.widen J.join 2
def delete12 := Barrier.widen J.delete 2
def reclaim12 := Barrier.widen J.reclaim 2

def Block12 (d : Directory) (root : ℕ) (handle : Point → ℕ) (H S : Finset Point)
    (weight phi : ℕ) (owned : Rows 12) : Prop :=
  J.Rep d root handle H S weight phi (Barrier.projectN 2 owned)

theorem Block12.space {d root handle H S weight phi owned}
    (h : Block12 J d root handle H S weight phi owned) :
    owned.keys.card ≤ J.C * (1 + weight) := by
  simpa using J.live_space h

abbrev port (i : Fin 10) : Fin J.regs := Fin.castLE J.hregs i

theorem makeSet12_runs (s : Store (J.regs + 1) 12) (safe : CallSafe12 s)
    (d : Directory) (p : Point) (dir : DirStored10 d (Barrier.projectN 2 s.heap) {p})
    (arg : s.base.reg (port J 0) = .ptr (d.base p)) :
    ∃ t owned root hnd phi work,
      (makeSet12 J).Runs s t work (J.C + s.size + 1) ∧
      t.heap = owned ∪ s.heap ∧ owned.Disjoint s.heap ∧
      t.base.reg (port J 9) = .ptr root ∧ t.base.reg (port J 8) = .ptr hnd ∧
      Block12 J d root (fun _ => hnd) {p} {p} 1 phi owned ∧ work + phi ≤ J.C + 4 := by
  have eq : s.heap = (∅ : Rows 12) ∪ s.heap := by simp
  have dis : (∅ : Rows 12).Disjoint s.heap := by intro i hi; exact (Finmap.notMem_empty hi).elim
  obtain ⟨u, new, root, hnd, phi, work, run, out, sep, rr, rh, rep, paid⟩ :=
    J.makeSet_runs d p (input s) (guardFrame s s.heap) rfl (guardDir eq dir) arg
  obtain ⟨t, step, regs, heap, hd⟩ := liftBlock safe eq dis run out sep
  refine ⟨t, _, root, hnd, phi, _, step.mono le_rfl ?_, heap, hd, regs ▸ rr, regs ▸ rh, ?_, by omega⟩
  · rw [guardSize eq]; unfold Store.size; omega
  · unfold Block12; rw [Barrier.projectN_heap]; exact rep


theorem join12_runs (s : Store (J.regs + 1) 12) (safe : CallSafe12 s)
    {d : Directory} {r₁ r₂ h₁ h₂ H₁ S₁ H₂ S₂ w₁ w₂ φ₁ φ₂} {a b f : Rows 12}
    (left : Block12 J d r₁ h₁ H₁ S₁ w₁ φ₁ a) (right : Block12 J d r₂ h₂ H₂ S₂ w₂ φ₂ b)
    (live : Disjoint S₁ S₂) (eq : s.heap = a ∪ b ∪ f) (ab : a.Disjoint b)
    (sep : (a ∪ b).Disjoint f) (dir : DirStored10 d (Barrier.projectN 2 f) (H₁ ∪ H₂))
    (arg₁ : s.base.reg (port J 0) = .ptr r₁) (arg₂ : s.base.reg (port J 1) = .ptr r₂) :
    ∃ t owned root phi work,
      (join12 J).Runs s t work (max (s.size + 1) (J.C * (1 + w₁ + w₂) + f.keys.card + 1)) ∧
      t.heap = owned ∪ f ∧ owned.Disjoint f ∧ t.base.reg (port J 9) = .ptr root ∧
      Block12 J d root (fun p => if p ∈ S₁ then h₁ p else h₂ p) (S₁ ∪ S₂) (S₁ ∪ S₂)
        (w₁ + w₂) phi owned ∧ work + phi ≤ φ₁ + φ₂ + J.C * (1 + w₁ + w₂) + 4 := by
  obtain ⟨start, hd⟩ := guardInput eq sep
  rw [Barrier.projectN_union] at start hd
  obtain ⟨af, bf⟩ := rows_disjoint_union_left.mp hd
  obtain ⟨u, new, root, phi, work, run, out, dis, rr, rep, paid⟩ :=
    J.join_runs d r₁ r₂ h₁ h₂ H₁ S₁ H₂ S₂ w₁ w₂ φ₁ φ₂ (input s) _ _ _
      left right live start (Barrier.projectN_disjoint 2 ab) af bf (guardDir eq dir) arg₁ arg₂
  obtain ⟨t, step, regs, heap, hd'⟩ := liftBlock safe eq sep run out dis
  rw [guardSize eq, ← Nat.add_assoc] at step
  exact ⟨t, _, root, phi, _, step, heap, hd', regs ▸ rr,
    by unfold Block12; rw [Barrier.projectN_heap]; exact rep, by omega⟩

theorem reclaim12_runs (s : Store (J.regs + 1) 12) (safe : CallSafe12 s)
    {d r h H S w φ} {a f : Rows 12} (block : Block12 J d r h H S w φ a)
    (eq : s.heap = a ∪ f) (sep : a.Disjoint f) (arg : s.base.reg (port J 9) = .ptr r) :
    ∃ t work, (reclaim12 J).Runs s t work (s.size + 1) ∧ t.heap = f ∧
      work ≤ J.C * (1 + a.keys.card) + 4 := by
  obtain ⟨start, hd⟩ := guardInput eq sep
  obtain ⟨u, work, run, out, paid⟩ := J.reclaim_runs d r h H S w φ (input s) _ _ block start hd arg
  have empty : u.heap = (∅ : Rows 10) ∪ guardFrame s f := by simpa using out
  obtain ⟨t, step, _, heap, _⟩ := liftBlock safe eq sep run empty (fun _ m => (Finmap.notMem_empty m).elim)
  have sz : (input s).size = s.size + 1 := guardSize (s := s) (o := ∅) (f := s.heap) (by simp)
  have zero : RecordFields.heap (Barrier.extraN 2 s.heap) (∅ : Rows 10) = ∅ := by
    apply Finmap.ext_lookup; intro i; simp
  rw [zero, Finmap.empty_union] at heap
  rw [sz, max_self] at step
  rw [Barrier.projectN_keys] at paid
  exact ⟨t, _, step, heap, by omega⟩

/-- Packet cells are in the output footprint. This removes any dependency on
the guard row before its release. -/
private theorem packetLocal {d : Directory} {a b : Rows 10} {w xs ids}
    (h : Packet10 d a w xs ids) (same : ∀ i ∈ ids, b.lookup i = a.lookup i) :
    Packet10 d b w xs ids := by
  induction ids generalizing w xs with
  | nil => cases xs <;> exact h
  | cons i is ih =>
    cases xs with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨head, row, rd, pt, tail⟩ := h
      exact ⟨head, row, (same i (.head _)).trans rd, pt, ih tail (fun j m => same j (.tail _ m))⟩

theorem delete12_runs (s : Store (J.regs + 1) 12) (safe : CallSafe12 s)
    {d r h H S w φ} {a f : Rows 12} (block : Block12 J d r h H S w φ a)
    {p : Point} (live : p ∈ S) (eq : s.heap = a ∪ f) (sep : a.Disjoint f)
    (dir : DirStored10 d (Barrier.projectN 2 f) H)
    (root : s.base.reg (port J 9) = .ptr r) (arg : s.base.reg (port J 0) = .ptr (h p)) :
    let report := JoinDelete.newlyVisible S (S.erase p)
    ∃ t owned packet H' phi work ids,
      (delete12 J).Runs s t work (max (s.size + 1) (J.C * (1 + w) + f.keys.card + 1)) ∧
      t.heap = owned ∪ packet ∪ f ∧ (owned ∪ packet).Disjoint f ∧ owned.Disjoint packet ∧
      packet.keys = ids.toFinset ∧ ids.Nodup ∧ t.base.reg (port J 9) = .ptr r ∧ H' ⊆ H ∧
      Block12 J d r h H' (S.erase p) w phi owned ∧
      (p ∉ UpperChain S → t.base.reg (port J 1) = .scalar 0 ∧ packet = ∅ ∧
        t.base.reg (port J 0) = .nil) ∧
      (p ∈ UpperChain S → t.base.reg (port J 1) = .scalar 1 ∧
        Packet10 d (Barrier.projectN 2 packet) (t.base.reg (port J 0)) report ids) ∧
      work + phi ≤ φ + J.C * (1 + report.length) + 4 := by
  intro report
  obtain ⟨start, hd⟩ := guardInput eq sep
  obtain ⟨u, new, pkt, hist, phi, work, ids, run, out, nf, pf, np, keys, nd, rr, sub,
    rep, hidden, visible, paid⟩ :=
    J.delete_runs d r h H S w φ p (input s) _ _ block live start hd (guardDir eq dir) root arg
  obtain ⟨t, step, regs, heap, hd'⟩ := liftBlock safe eq sep run out (rows_disjoint_union_left.mpr ⟨nf, pf⟩)
  rw [guardSize eq, ← Nat.add_assoc] at step
  rw [heap_union_extra] at heap hd'
  refine ⟨t, _, _, hist, phi, _, ids, step, heap, hd', heap_disjoint_extra _ np,
    by rw [RecordFields.keys, keys], nd, regs ▸ rr, sub, ?_, ?_, ?_, by dsimp only [report]; omega⟩
  · unfold Block12; rw [Barrier.projectN_heap]; exact rep
  · intro miss
    obtain ⟨flag, no, zero⟩ := hidden miss
    refine ⟨regs ▸ flag, finmap_eq_empty_of_keys ?_, regs ▸ zero⟩
    rw [RecordFields.keys, keys, no]; rfl
  · intro hit
    obtain ⟨flag, packet⟩ := visible hit
    refine ⟨regs ▸ flag, ?_⟩
    rw [regs, Barrier.projectN_heap]
    apply packetLocal packet
    intro i hi
    have m : i ∈ pkt := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr hi)
    rw [out, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr m)),
      Finmap.lookup_union_right (fun h => np i h m)]

theorem packetSpine12 {d : Directory} {a : Rows 12} {w xs ids}
    (h : Packet10 d (Barrier.projectN 2 a) w xs ids) :
    w = Arena.front ids .nil ∧ Arena.SpineAt 1 a ids ∧ ids.length = xs.length := by
  induction ids generalizing w xs with
  | nil =>
    cases xs with
    | nil => exact ⟨h, trivial, rfl⟩
    | cons => exact False.elim h
  | cons i ids ih =>
    cases xs with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨head, row, rd, _, tail⟩ := h
      obtain ⟨link, rest, len⟩ := ih tail
      rw [Barrier.projectN_lookup] at rd
      obtain ⟨r, lookup, rfl⟩ := Option.map_eq_some_iff.mp rd
      exact ⟨head, ⟨⟨r, lookup, link⟩, rest⟩, congrArg Nat.succ len⟩

theorem packetPoints12 {d : Directory} {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {a : Rows 12} {w xs ids} (base : ∀ p, d.base p = tkAddr (tag p))
    (h : Packet10 d (Barrier.projectN 2 a) w xs ids) :
    PointList12 tkAddr tag a w xs := by
  induction ids generalizing w xs with
  | nil => cases xs with
    | nil => exact h
    | cons => exact False.elim h
  | cons i ids ih =>
    cases xs with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨head, row, rd, pt, tail⟩ := h
      rw [Barrier.projectN_lookup] at rd
      obtain ⟨r, lookup, rfl⟩ := Option.map_eq_some_iff.mp rd
      rw [base] at pt
      exact ⟨i, r, r 1, head, lookup, pt, rfl, ih tail⟩

def freePacket12 (head next nil : Fin R) := sweepChain12 head next nil 1

theorem freePacket12_runs {head next nil : Fin R} (hn : head ≠ next) (hz : head ≠ nil)
    (nz : next ≠ nil) (s : Store R 12) {a f : Rows 12} {d : Directory} {xs ids}
    (eq : s.heap = a ∪ f) (dis : a.Disjoint f) (keys : a.keys = ids.toFinset) (nd : ids.Nodup)
    (packet : Packet10 d (Barrier.projectN 2 a) (s.reg head) xs ids) (z : s.reg nil = .nil) :
    ∃ t, (freePacket12 head next nil).Runs s t (4 * xs.length + 1) s.size ∧
      t.heap = f ∧ t.reg head = .nil ∧ t.reg nil = .nil ∧
      ∀ r, r ≠ head → r ≠ next → t.reg r = s.reg r := by
  obtain ⟨first, spine, len⟩ := packetSpine12 packet
  obtain ⟨t, run, out, keep⟩ :=
    sweepChain12_runs hn hz nz 1 s ids nd (eq ▸ spineAt_union_left spine) first z
  rw [eq, clearedRows_union_disjoint dis keys.symm] at out
  rw [len] at run
  exact ⟨t, run, out, keep⟩

section SlotOperations
open PointerMachine HeapFrame PrimaryTicket PrimaryCallList PrimaryChunkDLL
open Kinetic Parametric Parametric.Outer Parametric.Outer.Catalog
open Merger.Physical.BridgeCode
open scoped Classical

variable {σ : Type} {mergerOps : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {H : Type} {D : ℕ → ℕ} {hs : Merger.Spec mergerOps rep φ C} {A : Instance H D}
  {j : ℕ}

/-- Outside the book, the default value of TicketBook.tag can collide with
a live ticket (in particular ticket zero). Reserve the first unissued index
for that case when using a chunk routine's total tag function. -/
def issuedTag (b : TicketBook) (p : Point) : ℕ :=
  if p ∈ b.domain then b.tag p else b.next

/-- A descriptor belongs to exactly one rank and one active list. Field 2
belongs to the release spine and is independent of both lists. -/
structure Slot (j : ℕ) where
  addr : ℕ
  route : Tournament.Route (epochHeight j)
  root : ℕ
  handle : Point → ℕ
  hist : Finset Point
  live : Finset Point
  weight : ℕ
  phi : ℕ
  rb : Word
  first : Word
  last : Word
  chunks : List (List Point)
  blockRows : Rows 12
  chunkRows : Rows 12

def firstSlot (xs : List (Slot j)) := Arena.front (xs.map Slot.addr) .nil

def Slot.Stored (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (keys : Finset ℕ)
    (v : Slot j) : Prop :=
  Block12 J (ticketDir b tk) v.root v.handle v.hist v.live v.weight v.phi v.blockRows ∧
  ChunkTreeRep12 tk (issuedTag b) keys v.rb v.first v.last v.chunks v.chunkRows ∧
  v.chunks.flatten = UpperChain v.live ∧ 0 < v.weight ∧
  ∀ p ∈ v.hist, p ∈ b.domain ∧ tk (b.tag p) ∈ keys

def Slot.Matches (s : Catalog.Frame hs A j) (v : Slot j) : Prop :=
  v.live = (s.epoch.head.blocks.get v.route).lines ∧
  v.weight = (s.epoch.head.blocks.get v.route).weight ∧
  v.chunks = (ChainTree.sequence (s.chunks.get v.route)).map Piece.points

def Slot.Links (m : Rows 12) (v : Slot j) (next : Word) : Prop :=
  ∃ r, m.lookup v.addr = some r ∧ r 0 = .ptr v.root ∧ r 1 = v.rb ∧ r 3 = v.first ∧
    r 4 = v.last ∧ r 5 = .scalar v.weight ∧ r 7 = next

variable {J : PhysJoinDelete M} {s : Catalog.Frame hs A j} {b : TicketBook} {tk : ℕ → ℕ}
  {tickets : Rows 12}

section Journal
open IntervalTree Sentinels.Symbolic PolyPage PrimaryChunkRB PrimaryChunkTree
open Kinetic.ChainTree

theorem issuedTag_eq {p : Point} (hp : p ∈ b.domain) : issuedTag b p = b.tag p :=
  ite_eq_left hp

theorem issuedTag_mem {p : Point} : issuedTag b p ∈ Finset.range b.next ↔ p ∈ b.domain := by
  by_cases m : p ∈ b.domain
  · simp [issuedTag, m, (b.named m).1]
  · simp [issuedTag, m]

theorem issuedRow {p : Point} (hp : p ∈ b.domain) :
    RecordKeys.Row.ofPoint (issuedTag b) p = RecordKeys.Row.ofPoint b.tag p := by
  simp [RecordKeys.Row.ofPoint, powers, issuedTag_eq hp]

theorem ticketPoints12 {rt n pow hd ts} (book : TicketRep12 tickets b rt n pow hd ts) :
    ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (ts.tkAddr (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q) := by
  intro q hq
  have mem := issuedTag_mem.mp hq
  rw [issuedTag_eq mem, issuedRow mem]
  exact book.pointAt12 mem

private theorem arcs_named {lines calls w} {as : List Sentinels.Symbolic.Arc} {fromTag toTag}
    (a : ArcListOwned12 tk lines fromTag tickets calls w (as.map (RecordKeys.Arc.named toTag))) :
    ArcListOwned12 tk lines toTag tickets calls w (as.map (RecordKeys.Arc.named toTag)) := by
  induction as generalizing w with
  | nil => exact (show w = .nil from a)
  | cons arc rest ih =>
    obtain ⟨i, r, lo, hi, next, eq, rd, x, y, z, n, kind, m, kl, kh, _, _, tail⟩ := a
    exact ⟨i, r, lo, hi, next, eq, rd, x, y, z, n, kind, m, kl, kh,
      RecordKeys.Key.named_valid toTag arc.lo, RecordKeys.Key.named_valid toTag arc.hi, ih tail⟩

theorem reports_named {lines calls w} {rs : List Sentinels.Symbolic.Report} {fromTag toTag}
    (a : ReportListOwned12 tk lines fromTag tickets calls w (rs.map (RecordKeys.Report.named toTag))) :
    ReportListOwned12 tk lines toTag tickets calls w (rs.map (RecordKeys.Report.named toTag)) := by
  induction rs generalizing w with
  | nil => exact (show w = .nil from a)
  | cons r rest ih =>
    obtain ⟨i, row, lo, hi, arcs, next, eq, rd, x, y, z, n, kind, kl, kh, _, _, items, tail⟩ := a
    exact ⟨i, row, lo, hi, arcs, next, eq, rd, x, y, z, n, kind, kl, kh,
      RecordKeys.Key.named_valid toTag r.lo, RecordKeys.Key.named_valid toTag r.hi,
      arcs_named (as := r.arcs) items, ih tail⟩

/-- A window with the actual chunk boundaries used by the physical tree. -/
structure RepairWindow where
  left : List (List Point)
  before : Option (List Point)
  center : List Point
  after_ : Option (List Point)
  right : List (List Point)

namespace RepairWindow
variable (w : RepairWindow)
def retired := w.before.toList ++ [w.center] ++ w.after_.toList
def frag (p : Point) (xs : List Point) :=
  w.before.toList.flatten ++ Merger.splice p xs w.center ++ w.after_.toList.flatten
def born (h : ℕ) (p : Point) (xs : List Point) := packList h (w.frag p xs)
def fromBorder (z : Catalog.Border) (c : Piece) : RepairWindow :=
  ⟨z.left.map Piece.points, z.prev.map Piece.points, c.points, z.next.map Piece.points,
    z.right.map Piece.points⟩

structure Agrees (tr : Catalog.Tree) (h : ℕ) (p : Point) (xs : List Point) (patch : Patch) : Prop where
  source : content tr = w.left ++ w.before.toList ++ [w.center] ++ w.after_.toList ++ w.right
  prev : w.before = none → w.left = []
  next : w.after_ = none → w.right = []
  member : p ∈ w.center
  gone : patch.retired.map Piece.points = w.retired
  made : patch.born.map Piece.points = w.born h p xs
  result : content patch.tree = w.left ++ w.born h p xs ++ w.right
  lo : patch.left = w.left.flatten.getLast?
  hi : patch.right = w.right.flatten.head?

theorem of_update {tr : Catalog.Tree} {S : Finset Point} {h : ℕ} (pos : 0 < h)
    (valid : Represents tr S h) {p : Point} (hit : p ∈ UpperChain S) (base : ℕ) (xs : List Point) :
    ∃ v : RepairWindow, v.Agrees tr h p xs (Catalog.update tr base h p xs).ret := by
  have flat : (sequence tr).flatMap Piece.points = UpperChain S := valid.1
  have sort : ((sequence tr).flatMap Piece.points).Pairwise (fun a b => a.1 < b.1) :=
    flat ▸ upperChain_increasing S
  obtain ⟨c, hc, inC⟩ := List.mem_flatMap.mp (flat ▸ hit)
  obtain ⟨l, r, parts⟩ := List.append_of_mem hc
  obtain ⟨z, left, right⟩ := Border.around l r
  rw [← left, ← right] at parts
  let focus : Neighbors3 Piece := ⟨z.prev, c, z.next⟩
  have found : (focusCall (key p) tr).ret = some focus := by
    simpa [focus, z.close.1, z.close.2] using focus_hit parts inC sort
  have window : sequence tr = z.left ++ z.prev.toList ++ [c] ++ z.next.toList ++ z.right := by
    simpa [Border.pre, Border.post, List.append_assoc] using parts
  let v := fromBorder z c
  have fragEq : fragment focus p xs = v.frag p xs := by
    cases a : z.prev <;> cases b : z.next <;>
      simp [fragment, optPoints, focus, v, fromBorder, frag, a, b]
  have packed := packList_spec h pos (v.frag p xs)
  let chunks := v.born h p xs
  have made : (pieces base chunks).map Piece.points = chunks :=
    (pieces_spec base chunks (fun d hd => List.ne_nil_of_length_pos (packed.2 d hd).1)).1
  have written := (Catalog.writeWindow_spec z.left z.right z.prev z.next c window
    (ends_order sort) (pieces base chunks)).1
  obtain ⟨lo, hi, _⟩ := exterior z c parts sort
  refine ⟨v, ?_⟩
  simp only [Catalog.update, found, fragEq]
  constructor
  · simp [content, window, v, fromBorder]
    cases z.prev <;> cases z.next <;> rfl
  · intro e
    have hn : z.prev = none := by simpa [v, fromBorder] using e
    simp [v, fromBorder, z.leftEdge hn]
  · intro e
    have hn : z.next = none := by simpa [v, fromBorder] using e
    simp [v, fromBorder, z.rightEdge hn]
  · exact inC
  · simp [focus, v, fromBorder, retired]
    cases z.prev <;> cases z.next <;> rfl
  · exact made
  · change (sequence (Catalog.writeWindow tr c.last (z.prev.map Piece.last) (z.next.map Piece.last)
      (pieces base chunks)).ret).map Piece.points = _
    rw [written, List.map_append, List.map_append, made]; rfl
  · exact lo.trans (points_last z.left).symm
  · exact hi.trans (points_first z.right).symm

end RepairWindow

/-- Reports are named with the public book. The reserved index for missing
points does not occur in any emitted row. -/
theorem describe_issued {l r : Option Point} {cs : List (List Point)}
    (hl : ∀ p ∈ l, p ∈ b.domain) (hr : ∀ p ∈ r, p ∈ b.domain)
    (hc : ∀ c ∈ cs, ∀ p ∈ c, p ∈ b.domain) :
    (RecordKeys.describe (l.map (RecordKeys.Row.ofPoint (issuedTag b)))
      (r.map (RecordKeys.Row.ofPoint (issuedTag b)))
      (cs.map (List.map (RecordKeys.Row.ofPoint (issuedTag b))))).ret =
      (Sentinels.Symbolic.describe l r cs).ret.map (RecordKeys.Report.named b.tag) := by
  have opt (a : Option Point) (ok : ∀ p ∈ a, p ∈ b.domain) :
      a.map (RecordKeys.Row.ofPoint (issuedTag b)) = a.map (RecordKeys.Row.ofPoint b.tag) := by
    cases a with
    | none => rfl
    | some p => simp [issuedRow (ok p rfl)]
  have rows : cs.map (List.map (RecordKeys.Row.ofPoint (issuedTag b))) =
      cs.map (List.map (RecordKeys.Row.ofPoint b.tag)) :=
    List.map_congr_left fun c h => List.map_congr_left fun p m => issuedRow (hc c h p m)
  rw [opt l hl, opt r hr, rows, RecordKeys.describe_named]

abbrev EditStore := PointerMachine.Store 48 12
def editRegs : ChunkRegs 48 :=
  ⟨Fin.castAdd 3, fun _ _ h => Fin.ext (congrArg (@Fin.val 48) h)⟩

def publish12 : Routine 48 12 := appendPublishCall12 6 8 45 46 5 4 47 44
def eraseCall12 : Routine 48 12 := appendEraseCall12 11 45 46 5 4 47 44

structure Calls12 (tk : ℕ → ℕ) (b : TicketBook) (tickets calls : Rows 12)
    (u : EditStore) (cs : List RecordKeys.Call) : Prop where
  pool : ∃ order, CallPool12 tickets calls (u.reg 5) order
  chain : ∃ addrs, CallChain12 tk (Finset.range b.next) b.tag tickets calls addrs (u.reg 45) (u.reg 46) cs

theorem Calls12.empty (u : EditStore) (a : u.reg 5 = .nil) (x : u.reg 45 = .nil) (y : u.reg 46 = .nil) :
    Calls12 tk b tickets ∅ u [] :=
  ⟨⟨[], a ▸ CallPool12.empty tickets⟩, ⟨[], x, y⟩⟩

def FixedEdit (u v : EditStore) := ∀ i : Fin 48, i.val ≤ 11 → i ≠ 5 → v.reg i = u.reg i

theorem publish12_runs (u : EditStore) {calls f : Rows 12} {cs gone rs}
    (eq : u.heap = calls ∪ f) (dis : calls.Disjoint f)
    (invar : Calls12 tk b tickets calls u cs) (zero : u.reg 4 = .nil)
    (inside : ∀ i ∈ gone, i ∈ Finset.range b.next)
    (old : TkList12 tk calls (u.reg 6) gone)
    (reports : ReportListOwned12 tk (Finset.range b.next) b.tag tickets calls (u.reg 8) rs) :
    ∃ t a, publish12.Runs u t 30 (u.size + 1) ∧ t.heap = a ∪ f ∧ a.Disjoint f ∧
      a.keys.card = calls.keys.card + 1 ∧
      Calls12 tk b tickets a t (cs ++ [.publish gone rs]) ∧ FixedEdit u t := by
  obtain ⟨⟨_, pool⟩, ⟨_, chain⟩⟩ := invar
  obtain ⟨t, a, order, ids, run, heap, sep, pool', size, chain', keep⟩ :=
    appendPublishCall12_runs (show ([6, 8, 45, 46, 5, 4, 47, 44] : List (Fin 48)).Nodup by decide)
      u eq dis pool zero inside old reports chain
  refine ⟨t, a, run, heap, sep, size, ⟨⟨order, pool'⟩, ⟨ids, chain'⟩⟩, ?_⟩
  intro i hi h5
  exact keep i (by omega) (by omega) h5 (by omega) (by omega)

theorem eraseCall12_runs (u : EditStore) {calls f : Rows 12} {cs i}
    (eq : u.heap = calls ∪ f) (dis : calls.Disjoint f)
    (invar : Calls12 tk b tickets calls u cs) (zero : u.reg 4 = .nil)
    (target : u.reg 11 = .ptr (tk i)) (mem : tk i ∈ tickets.keys) (valid : i < b.next) :
    ∃ t a, eraseCall12.Runs u t 30 (u.size + 1) ∧ t.heap = a ∪ f ∧ a.Disjoint f ∧
      a.keys.card = calls.keys.card + 1 ∧
      Calls12 tk b tickets a t (cs ++ [.erase i]) ∧ FixedEdit u t := by
  obtain ⟨⟨_, pool⟩, ⟨_, chain⟩⟩ := invar
  obtain ⟨t, a, order, ids, run, heap, sep, pool', size, chain', keep⟩ :=
    appendEraseCall12_runs (show ([11, 45, 46, 5, 4, 47, 44] : List (Fin 48)).Nodup by decide)
      u eq dis pool zero target mem (Finset.mem_range.mpr valid) chain
  refine ⟨t, a, run, heap, sep, size, ⟨⟨order, pool'⟩, ⟨ids, chain'⟩⟩, ?_⟩
  intro j hi h5
  exact keep j (by omega) (by omega) h5 (by omega) (by omega)

def EditTree (tk : ℕ → ℕ) (b : TicketBook) (tickets own : Rows 12)
    (u : EditStore) (cs : List (List Point)) :=
  ChunkTreeRep12 tk (issuedTag b) tickets.keys (u.reg 0) (u.reg 1) (u.reg 2) cs own

theorem FixedEdit.tree {u t : EditStore} (keep : FixedEdit u t) {own cs}
    (h : EditTree tk b tickets own u cs) : EditTree tk b tickets own t cs := by
  unfold EditTree; rw [keep 0 (by decide) (by decide), keep 1 (by decide) (by decide),
    keep 2 (by decide) (by decide)]; exact h

private theorem vertex_domain {S : Finset Point} (domain : ∀ p ∈ S, p ∈ b.domain)
    {p : Point} (m : p ∈ UpperChain S) : p ∈ b.domain :=
  domain p (upperVertices_subset S (mem_upperChain.mp m))

theorem packetPointsIssued {a : Rows 12} {w xs ids}
    (h : Packet10 (ticketDir b tk) (Barrier.projectN 2 a) w xs ids)
    (dom : ∀ p ∈ xs, p ∈ b.domain) : PointList12 tk (issuedTag b) a w xs := by
  have pts := packetPoints12 (tkAddr := tk) (tag := b.tag) (fun _ => rfl) h
  clear h
  induction xs generalizing w with
  | nil => exact (show w = .nil from pts)
  | cons p ps ih =>
    obtain ⟨i, r, n, eq, rd, pt, nxt, tail⟩ := pts
    refine ⟨i, r, n, eq, rd, ?_, nxt, ih (fun q m => dom q (.tail _ m)) tail⟩
    rw [issuedTag_eq (dom p (.head _))]; exact pt


open DCH.Columns.TreeMachine (insertionRate deletionRate)

theorem Calls12.extend {u v : EditStore} {a c cs order}
    (h : Calls12 tk b tickets a u cs) (pool : CallPool12 tickets c (v.reg 5) order)
    (sub : ∀ i r, a.lookup i = some r → c.lookup i = some r)
    (keep : ∀ r, (∀ i : Fin 45, r ≠ editRegs.reg i) → v.reg r = u.reg r) :
    Calls12 tk b tickets c v cs := by
  obtain ⟨ids, chain⟩ := h.chain
  refine ⟨⟨_, pool⟩, ids, ?_⟩
  rw [keep 45 (by decide), keep 46 (by decide)]
  exact chain.mono sub

def buildPublish12 : Routine 48 12 := .seq 44 (packAndBuild12 editRegs) publish12

def buildCost (xs : List Point) (h : ℕ) :=
  let n := (packList h xs).length
  315 * xs.length + n * (insertionRate * (2 * Nat.log2 (n + 1) + 3) + 250) + 132

/-- Pack a new block's upper chain and append its publication, retaining any
earlier journal entries and the list of retiring handles. -/
theorem buildPublish12_runs (u : EditStore) {a f : Rows 12} {cs gone xs} {h : ℕ}
    (pos : 0 < h) (eq : u.heap = a ∪ (tickets ∪ f)) (sep : a.Disjoint (tickets ∪ f))
    (tf : tickets.Disjoint f) (calls : Calls12 tk b tickets a u cs)
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (domain : ∀ q ∈ xs, q ∈ b.domain) (ord : (xs.map Prod.fst).Pairwise (· < ·))
    (src : PointList12 tk (issuedTag b) (tickets ∪ f) (u.reg 10) xs)
    (width : u.reg 3 = .scalar h) (zero : u.reg 4 = .nil)
    (old : TkList12 tk a (u.reg 6) gone) (inside : ∀ i ∈ gone, i ∈ Finset.range b.next) :
    let chunks := packList h xs
    let reports := (Sentinels.Symbolic.describe none none chunks).ret
    ∃ t o c, buildPublish12.Runs u t (buildCost xs h) (u.size + 6 * xs.length + 3 * chunks.length + 5) ∧
      t.heap = c ∪ (o ∪ (tickets ∪ f)) ∧ c.Disjoint (o ∪ (tickets ∪ f)) ∧ o.Disjoint (tickets ∪ f) ∧
      EditTree tk b tickets o t chunks ∧
      Calls12 tk b tickets c t (cs ++ [.publish gone (reports.map (RecordKeys.Report.named b.tag))]) ∧
      c.keys.card = a.keys.card + 3 * (xs.length + chunks.length) + 1 ∧
      t.reg 3 = .scalar h ∧ t.reg 4 = .nil := by
  intro chunks reports
  obtain ⟨at', af⟩ := rows_disjoint_union_right.mp sep
  obtain ⟨_, pool⟩ := calls.pool
  obtain ⟨v, o, c, _, k, run, pay, heap, oc, ofr, cf, tree, pool', card, sub, rep', keep,
      width', zero', gone', _⟩ :=
    packAndBuild12_runs editRegs u pos eq at' af tf cl pts
      (fun q m => issuedTag_mem.mpr (domain q m)) ord src pool width zero
  have ok : ∀ d ∈ chunks, ∀ q ∈ d, q ∈ b.domain := by
    intro d hd q hq
    apply domain
    rw [← (packList_spec h pos xs).1]
    exact List.mem_flatten.mpr ⟨d, hd, hq⟩
  have desc := describe_issued (b := b) (l := none) (r := none) (by simp) (by simp) ok
  simp only [Option.map_none] at desc
  rw [desc] at rep'
  rw [rows_union_comm oc, rows_union_assoc] at heap
  have old' : TkList12 tk c (v.reg 6) gone := by
    change v.reg 6 = u.reg 6 at gone'
    rw [gone']; exact old.mono sub
  obtain ⟨t, c', step, out, sep', size, next, fixed⟩ :=
    publish12_runs v heap (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm oc, cf⟩)
      (calls.extend pool' sub keep) zero' inside old' (reports_named rep')
  refine ⟨t, o, c', (Routine.seq_runs 44 run step).mono ?_ ?_, out, sep', ofr, fixed.tree tree,
    next, by rw [size, card], (fixed 3 (by decide) (by decide)).trans width',
    (fixed 4 (by decide) (by decide)).trans zero'⟩
  · dsimp only [buildCost]; omega
  · have := run.output_size; dsimp [chunks]; omega


def repairPublish12 : Routine 48 12 := .seq 44 (repairChunkTree12 editRegs) publish12

def PatchGone (b : TicketBook) (z : Patch) := z.retired.flatMap fun c => c.points.map b.tag

def patchCall (b : TicketBook) (z : Patch) : RecordKeys.Call :=
  .publish (PatchGone b z) ((symbolicReports z.left z.right z.born).map (RecordKeys.Report.named b.tag))

def patchWork (tr : Catalog.Tree) (z : Patch) (xs : List Point) :=
  (3 * deletionRate + 22) * (2 * Nat.log2 ((content tr).length + 1) + 3) +
  70 * totalPts (z.retired.map Piece.points) + 30 * xs.length +
  316 * totalPts (z.born.map Piece.points) +
  z.born.length * (insertionRate * (2 * Nat.log2 ((content z.tree).length + 1) + 3) + 250) + 552

def patchRows (z : Patch) := totalPts (z.retired.map Piece.points) +
  3 * (totalPts (z.born.map Piece.points) + z.born.length) + 1

theorem RepairWindow.Agrees.tags {w : RepairWindow} {tr h p xs z}
    (agree : w.Agrees tr h p xs z)
    (dom : ∀ q ∈ (content tr).flatten, q ∈ b.domain) :
    w.retired.flatten.map (issuedTag b) = PatchGone b z ∧
      ∀ i ∈ PatchGone b z, i ∈ Finset.range b.next := by
  have gone : PatchGone b z = w.retired.flatten.map b.tag := by
    rw [← agree.gone]
    simp [PatchGone, List.flatMap_def, List.map_flatten, Function.comp_def]
  have all : ∀ q ∈ w.retired.flatten, q ∈ b.domain := by
    intro q m
    apply dom
    rw [agree.source]
    simp only [RepairWindow.retired, List.flatten_append, List.mem_append] at m ⊢
    tauto
  rw [gone]
  refine ⟨List.map_congr_left (fun q m => issuedTag_eq (all q m)), ?_⟩
  intro i hi
  obtain ⟨q, m, rfl⟩ := List.mem_map.mp hi
  exact Finset.mem_range.mpr (b.named (all q m)).1

theorem repairPublish12_runs (u : EditStore) {o a f : Rows 12} {cs tr S p base} {h : ℕ}
    (pos : 0 < h) (valid : Represents tr S h) (hit : p ∈ UpperChain S)
    (domain : ∀ q ∈ S, q ∈ b.domain)
    (eq : u.heap = o ∪ a ∪ (tickets ∪ f)) (oc : o.Disjoint a)
    (ofr : o.Disjoint (tickets ∪ f)) (af : a.Disjoint (tickets ∪ f)) (tf : tickets.Disjoint f)
    (tree : EditTree tk b tickets o u (content tr)) (calls : Calls12 tk b tickets a u cs)
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (src : PointList12 tk (issuedTag b) f (u.reg 10) (JoinDelete.newlyVisible S (S.erase p)))
    (target : u.reg 11 = .ptr (tk (b.tag p)))
    (width : u.reg 3 = .scalar h) (zero : u.reg 4 = .nil) :
    let xs := JoinDelete.newlyVisible S (S.erase p)
    let z := (Catalog.update tr base h p xs).ret
    ∃ t o' c, repairPublish12.Runs u t (patchWork tr z xs)
        (u.size + totalPts (z.retired.map Piece.points) + 4 * totalPts (z.born.map Piece.points) +
          5 * z.born.length + 5) ∧
      t.heap = c ∪ (o' ∪ (tickets ∪ f)) ∧ c.Disjoint (o' ∪ (tickets ∪ f)) ∧ o'.Disjoint (tickets ∪ f) ∧
      EditTree tk b tickets o' t (content z.tree) ∧ Calls12 tk b tickets c t (cs ++ [patchCall b z]) ∧
      c.keys.card = a.keys.card + patchRows z ∧
      t.reg 3 = .scalar h ∧ t.reg 4 = .nil ∧ t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 := by
  intro xs z
  obtain ⟨w, hw⟩ : ∃ w : RepairWindow, w.Agrees tr h p xs z :=
    RepairWindow.of_update pos valid hit base xs
  have valid' : Represents z.tree (S.erase p) h := (Catalog.update_ok tr S h base pos valid p hit xs rfl).1
  have up := valid'.1
  rw [hw.result, List.flatten_append, List.flatten_append, RepairWindow.born,
    (packList_spec h pos _).1] at up
  have ord : ((content tr).flatten.map Prod.fst).Pairwise (· < ·) := by
    rw [valid.1]; exact List.pairwise_map.mpr (upperChain_increasing S)
  have ord' : ((w.left.flatten ++ w.frag p xs ++ w.right.flatten).map Prod.fst).Pairwise (· < ·) := by
    rw [up]; exact List.pairwise_map.mpr (upperChain_increasing _)
  have dom : ∀ q ∈ (content tr).flatten, q ∈ b.domain := by
    rw [valid.1]; exact fun _ m => vertex_domain domain m
  have dom' : ∀ q ∈ UpperChain (S.erase p), q ∈ b.domain :=
    fun _ m => vertex_domain (fun q hq => domain q (Finset.mem_of_mem_erase hq)) m
  have exp : ∀ q ∈ xs, issuedTag b q ∈ Finset.range b.next :=
    fun q m => issuedTag_mem.mpr (dom' q (List.mem_filter.mp m).1)
  have inside : ∀ c ∈ content tr, ∀ q ∈ c, issuedTag b q ∈ Finset.range b.next :=
    fun c m q hq => issuedTag_mem.mpr (dom q (List.mem_flatten.mpr ⟨c, m, hq⟩))
  have tgt : u.reg 11 = .ptr (tk (issuedTag b p)) := by rw [issuedTag_eq (vertex_domain domain hit), target]
  obtain ⟨ot, of'⟩ := rows_disjoint_union_right.mp ofr
  obtain ⟨at', af'⟩ := rows_disjoint_union_right.mp af
  obtain ⟨_, pool⟩ := calls.pool
  obtain ⟨v, o', c, _, _, _, run, pay, heap, oc', ofr', cf, tree', pool', card, sub, old,
      reports, keep, width', zero', packet, tgt'⟩ :=
    repairChunkTree12_runs editRegs u pos eq oc ot of' at' af' tf tree hw.source hw.prev hw.next
      hw.member ord ord' cl pts inside exp pool src tgt width zero
  obtain ⟨gone, inGone⟩ := hw.tags dom
  unfold RepairWindow.retired at gone
  rw [gone] at old
  have after : ∀ q ∈ (w.left ++ w.born h p xs ++ w.right).flatten, q ∈ b.domain := by
    rw [← hw.result, valid'.1]; exact dom'
  simp only [List.flatten_append, List.mem_append] at after
  have desc := describe_issued (b := b) (l := w.left.flatten.getLast?) (r := w.right.flatten.head?)
    (cs := w.born h p xs)
    (fun q m => after q (.inl (.inl (List.mem_of_getLast? m))))
    (fun q m => after q (.inr (List.mem_of_head? m)))
    (fun d hd q m => after q (.inl (.inr (List.mem_flatten.mpr ⟨d, hd, m⟩))))
  unfold RepairWindow.born RepairWindow.frag at desc
  rw [desc] at reports
  rw [rows_union_comm oc', rows_union_assoc] at heap
  obtain ⟨t, c', step, out, dis, size, next, fixed⟩ :=
    publish12_runs v heap (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm oc', cf⟩)
      (calls.extend pool' sub keep) zero' inGone old.toList (reports_named reports)
  have cnt : totalPts (z.born.map Piece.points) = (w.frag p xs).length := by
    rw [hw.made, RepairWindow.born, totalPts, ← List.length_flatten, (packList_spec h pos _).1]
  have len : z.born.length = (w.born h p xs).length := by rw [← hw.made, List.length_map]
  refine ⟨t, o', c', (Routine.seq_runs 44 run step).mono ?_ ?_, out, dis, ofr', ?_, ?_, ?_,
    (fixed 3 (by decide) (by decide)).trans width', (fixed 4 (by decide) (by decide)).trans zero',
    (fixed 10 (by decide) (by decide)).trans packet, (fixed 11 (by decide) (by decide)).trans tgt'⟩
  · rw [patchWork, cnt, len, hw.gone, hw.result]
    unfold RepairWindow.retired RepairWindow.born RepairWindow.frag; omega
  · rw [cnt, len, hw.gone]
    have := run.output_size
    unfold RepairWindow.retired RepairWindow.born RepairWindow.frag; omega
  · rw [hw.result]; exact fixed.tree tree'
  · rw [patchCall, symbolicReports, hw.lo, hw.hi, hw.made]; exact next
  · rw [size, card, patchRows, cnt, len, hw.gone]
    unfold RepairWindow.retired RepairWindow.born RepairWindow.frag; omega


def issuedPatch (tr : Catalog.Tree) (base h : ℕ) (S : Finset Point) (p : Point) : Option Patch :=
  if p ∈ UpperChain S then some (Catalog.update tr base h p (JoinDelete.newlyVisible S (S.erase p))).ret
  else none

def eraseJournal12 : Routine 48 12 :=
  .seq 44 (.branch (.equal 47 44) repairPublish12 (.skip 48 12))
    (.seq 44 eraseCall12 (freePacket12 10 47 4))

def eraseWork (tr : Catalog.Tree) (patch : Option Patch) (xs : List Point) :=
  ((patch.map fun z => patchWork tr z xs).getD 0) + 4 * xs.length + 40

def eraseRows (patch : Option Patch) := (patch.map patchRows).getD 0 + 1

def erasePeak (patch : Option Patch) :=
  (patch.map fun z => totalPts (z.retired.map Piece.points) + 4 * totalPts (z.born.map Piece.points) +
    5 * z.born.length + 5).getD 0 + 1

def eraseJournal (b : TicketBook) (p : Point) (patch : Option Patch) :=
  patch.toList.map (patchCall b) ++ [.erase (b.tag p)]

theorem eraseJournal_eq {dep} (z : Removed rep dep) :
    eraseJournal b z.primary.point z.patch =
      (z.symbolic b.tag).map (RecordKeys.Call.named b.tag) := by
  cases hp : z.patch <;> simp [eraseJournal, Removed.symbolic, hp, RecordKeys.Call.named, patchCall, PatchGone]

private theorem movePacket {a o t p f : Rows 12}
    (ad : a.Disjoint (o ∪ (t ∪ (p ∪ f)))) (od : o.Disjoint (t ∪ (p ∪ f)))
    (td : t.Disjoint (p ∪ f)) (pd : p.Disjoint f) :
    a ∪ (o ∪ (t ∪ (p ∪ f))) = p ∪ (a ∪ (o ∪ (t ∪ f))) ∧ p.Disjoint (a ∪ (o ∪ (t ∪ f))) := by
  simp only [rows_disjoint_union_right] at ad od td ⊢
  refine ⟨?_, rows_disjoint_comm ad.2.2.1, rows_disjoint_comm od.2.1, rows_disjoint_comm td.1, pd⟩
  rw [← rows_union_assoc t p, rows_union_comm td.1, rows_union_assoc,
    ← rows_union_assoc o p, rows_union_comm od.2.1, rows_union_assoc,
    ← rows_union_assoc a p, rows_union_comm ad.2.2.1, rows_union_assoc]

/-- Consume the visibility flag and packet from deletion. A hidden deletion
leaves the stored tree untouched. Both paths return the exact journal and
release the entire exposed-point packet. -/
theorem eraseJournal12_runs (u : EditStore) {o pkt f : Rows 12} {tr S p} (base : ℕ) {h : ℕ}
    (pos : 0 < h) (valid : Represents tr S h) (mem : p ∈ S)
    (domain : ∀ q ∈ S, q ∈ b.domain)
    (eq : u.heap = o ∪ (tickets ∪ (pkt ∪ f))) (ofr : o.Disjoint (tickets ∪ (pkt ∪ f)))
    (tf : tickets.Disjoint (pkt ∪ f)) (pf : pkt.Disjoint f)
    (tree : EditTree tk b tickets o u (content tr))
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (empty : Calls12 tk b tickets ∅ u [])
    (target : u.reg 11 = .ptr (tk (b.tag p)))
    (width : u.reg 3 = .scalar h) (zero : u.reg 4 = .nil) (one : u.reg 44 = .scalar 1)
    (miss : p ∉ UpperChain S → u.reg 47 = .scalar 0 ∧ pkt = ∅ ∧ u.reg 10 = .nil)
    {ids : List ℕ} (keys : pkt.keys = ids.toFinset) (nd : ids.Nodup)
    (seen : p ∈ UpperChain S → u.reg 47 = .scalar 1 ∧
      Packet10 (ticketDir b tk) (Barrier.projectN 2 pkt) (u.reg 10) (JoinDelete.newlyVisible S (S.erase p)) ids) :
    let xs := JoinDelete.newlyVisible S (S.erase p)
    let patch := issuedPatch tr base h S p
    let tr' := (patch.map Patch.tree).getD tr
    ∃ t o' c, eraseJournal12.Runs u t (eraseWork tr patch xs) (u.size + erasePeak patch) ∧
      t.heap = c ∪ (o' ∪ (tickets ∪ f)) ∧ c.Disjoint (o' ∪ (tickets ∪ f)) ∧ o'.Disjoint (tickets ∪ f) ∧
      EditTree tk b tickets o' t (content tr') ∧ Represents tr' (S.erase p) h ∧
      Calls12 tk b tickets c t (eraseJournal b p patch) ∧ c.keys.card = eraseRows patch ∧
      t.reg 4 = .nil ∧ t.reg 10 = .nil ∧ t.reg 11 = u.reg 11 := by
  intro xs patch tr'
  have packet : Packet10 (ticketDir b tk) (Barrier.projectN 2 pkt) (u.reg 10) xs ids := by
    by_cases hit : p ∈ UpperChain S
    · exact (seen hit).2
    · obtain ⟨_, no, nil⟩ := miss hit
      have nilIds : ids = [] := by simpa [no] using keys.symm
      have nilPts : xs = [] := by simp [xs, JoinDelete.newlyVisible, chain_hidden mem hit]
      rw [nilPts, nilIds]; exact nil
  have pre : ∃ v o' a, (Routine.branch (.equal 47 44) repairPublish12 (.skip 48 12)).Runs u v
        ((patch.map fun z => patchWork tr z xs).getD 0 + 1) (u.size + (erasePeak patch - 1)) ∧
      v.heap = a ∪ (o' ∪ (tickets ∪ (pkt ∪ f))) ∧ a.Disjoint (o' ∪ (tickets ∪ (pkt ∪ f))) ∧
      o'.Disjoint (tickets ∪ (pkt ∪ f)) ∧ EditTree tk b tickets o' v (content tr') ∧
      Represents tr' (S.erase p) h ∧ Calls12 tk b tickets a v (patch.toList.map (patchCall b)) ∧
      a.keys.card = (patch.map patchRows).getD 0 ∧ v.reg 4 = .nil ∧
      v.reg 10 = u.reg 10 ∧ v.reg 11 = u.reg 11 := by
    by_cases hit : p ∈ UpperChain S
    · have test : (Comparison.equal 47 44).target u = some true := by
        simp [Comparison.target, (seen hit).1, one]
      have src := packetPointsIssued packet (fun q m =>
        vertex_domain (S := S.erase p) (fun k hk => domain k (Finset.mem_of_mem_erase hk)) (List.mem_filter.mp m).1)
      have old : u.heap = o ∪ ∅ ∪ (tickets ∪ (pkt ∪ f)) := by simpa using eq
      obtain ⟨v, o', c, run, heap, dis, sep, tree', next, card, _, zero', keep, same⟩ :=
        repairPublish12_runs (base := base) u pos valid hit domain old (fun _ _ m => (Finmap.notMem_empty m).elim) ofr
          (fun _ m => (Finmap.notMem_empty m).elim) tf tree empty cl pts
          (src.mono fun i _ rd => by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd])
          target width zero
      have step := Routine.branch_runs (Q := Routine.skip 48 12) test run
      simp only [tr', patch, issuedPatch, ite_eq_left hit, Option.map_some, Option.getD_some, Option.toList_some,
        List.map_cons, List.map_nil, erasePeak, Nat.add_sub_cancel]
      refine ⟨v, o', c, step.mono le_rfl ?_, heap, dis, sep, tree',
        (Catalog.update_ok tr S h base pos valid p hit xs rfl).1, next, ?_, zero', keep, same⟩
      · omega
      · simpa using card
    · have test : (Comparison.equal 47 44).target u = some false := by
        simp [Comparison.target, (miss hit).1, one]
      have step := Routine.branch_runs (P := repairPublish12) (Q := Routine.skip 48 12) test (Routine.skip_runs u)
      simp only [tr', patch, issuedPatch, ite_eq_right hit, Option.map_none, Option.getD_none, Option.toList_none,
        List.map_nil, erasePeak, Nat.add_sub_cancel, Nat.add_zero]
      rw [max_self] at step
      exact ⟨u, o, ∅, step, by simpa using eq, fun _ m => (Finmap.notMem_empty m).elim, ofr, tree,
        ⟨valid.1.trans (chain_hidden mem hit).symm, valid.2⟩, empty, by simp, zero, rfl, rfl⟩
  obtain ⟨v, o', a, run, heap, dis, sep, tree', valid', calls, size, nil, saved, same⟩ := pre
  have hp := domain p mem
  have read := pts p (issuedTag_mem.mpr hp)
  rw [issuedTag_eq hp] at read
  obtain ⟨r, rd, _⟩ := read
  obtain ⟨w, c, step, out, dis', card, next, fixed⟩ :=
    eraseCall12_runs v heap dis calls nil (same.trans target)
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)) (b.named hp).1
  obtain ⟨swap, split⟩ := movePacket dis' sep tf pf
  rw [← saved, ← fixed 10 (by decide) (by decide)] at packet
  obtain ⟨t, free, final, clear, zero', keep⟩ :=
    freePacket12_runs (head := 10) (next := 47) (nil := 4) (by decide) (by decide) (by decide) w
      (out.trans swap) split keys nd packet ((fixed 4 (by decide) (by decide)).trans nil)
  refine ⟨t, o', c, (Routine.seq_runs 44 run (Routine.seq_runs 44 step free)).mono ?_ ?_, final,
    ?_, ?_, ?_, valid', ?_, by rw [card, size, eraseRows], zero', clear,
    (keep 11 (by decide) (by decide)).trans ((fixed 11 (by decide) (by decide)).trans same)⟩
  · dsimp only [eraseWork]; omega
  · have := step.output_size
    have := run.output_size
    unfold erasePeak at *; omega
  · simp only [rows_disjoint_union_right] at dis' ⊢; exact ⟨dis'.1, dis'.2.1, dis'.2.2.2⟩
  · simp only [rows_disjoint_union_right] at sep ⊢; exact ⟨sep.1, sep.2.2⟩
  · unfold EditTree; rw [keep 0 (by decide) (by decide), keep 1 (by decide) (by decide),
      keep 2 (by decide) (by decide)]; exact fixed.tree tree'
  · obtain ⟨⟨order, pool⟩, ⟨addrs, chain⟩⟩ := next
    refine ⟨⟨order, ?_⟩, ⟨addrs, ?_⟩⟩
    · rw [keep 5 (by decide) (by decide)]; exact pool
    · rw [keep 45 (by decide) (by decide), keep 46 (by decide) (by decide)]; exact chain


section Cost

def insertUnit := 9 * insertionRate + 250
def deleteRate := 9 * (3 * deletionRate + 22) + 42 * insertUnit + 32000

def exposureRate (j : ℕ) := insertUnit * (degreeLog j + 1) + 700

private theorem log_bound {n : ℕ} (cap : n ≤ 2^(j+1)) : (n+1).log2 ≤ j+2 := by
  rw [Nat.log2_eq_log_two]
  have pow : 0 < 2^(j+1) := by positivity
  have inc : n+1 ≤ 2^(j+2) := by rw [pow_succ]; omega
  exact (Nat.log_mono_right (b := 2) inc).trans_eq (Nat.log_pow (by decide) _)

private theorem content_bound {tr S h} (valid : Represents tr S h)
    (cap : S.card ≤ 2^(j+1)) : ((content tr).length+1).log2 ≤ j+2 := by
  apply log_bound
  rw [content, List.length_map]
  have pts : (sequence tr).flatMap Piece.points = UpperChain S := valid.1
  have n := count_le_points (sequence tr)
  rw [pts] at n
  exact n.trans ((chain_size S).trans cap)

private theorem packed_bound {tr S h} (valid : Represents tr S h)
    {L R zs} (parts : sequence tr = L ++ zs ++ R) :
    totalPts (zs.map Piece.points) ≤ 2 * (zs.length * h) := by
  have each : ∀ z ∈ zs, z.points.length ≤ 2*h := fun z m =>
    (valid.2 z.points (List.mem_map_of_mem (by rw [parts]; simp [m]))).2.1.le
  have n := List.sum_le_sum (l := zs) (f := fun z => z.points.length) (g := fun _ => 2*h) each
  simpa [totalPts, Function.comp_def, mul_left_comm, mul_assoc, mul_comm] using n

theorem rank_cross (big : 256 ≤ j) :
    j+1 ≤ (degreeLog j + 1) * rankBudget j ∧ (degreeLog j + 1) * rankBudget j ≤ 6*j := by
  have low := (epoch_scales big).1
  have high := (epoch_scales big).2.2.2.1
  have r := Nat.mod_lt (j+1) low
  have m := Nat.mod_add_div (j+1) (degreeLog j)
  rw [Nat.mul_add, Nat.mul_one] at high
  refine ⟨?_, by omega⟩
  calc
    j+1 ≤ degreeLog j * rankBudget j := by
      unfold rankBudget; rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem batch_bound (big : 256 ≤ j) {n k l : ℕ}
    (size : n * rankBudget j ≤ k + l * rankBudget j) {log : ℕ} (lg : log ≤ j+2) :
    n * (insertionRate * (2 * log + 3) + 250) ≤
      insertUnit * (degreeLog j + 1) * k + 6 * l * insertUnit * j := by
  have cross := rank_cross big
  calc
    _ ≤ n * (insertUnit * (j+1)) := by
      apply Nat.mul_le_mul_left
      have b := Nat.mul_le_mul_left insertionRate (show 2 * log + 3 ≤ 9 * (j+1) by omega)
      unfold insertUnit
      nlinarith only [b]
    _ ≤ n * (insertUnit * ((degreeLog j + 1) * rankBudget j)) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ cross.1)
    _ = insertUnit * (degreeLog j + 1) * (n * rankBudget j) := by ring
    _ ≤ insertUnit * (degreeLog j + 1) * (k + l * rankBudget j) := Nat.mul_le_mul_left _ size
    _ = insertUnit * (degreeLog j + 1) * k + l * insertUnit * ((degreeLog j + 1) * rankBudget j) := by ring
    _ ≤ _ := by
      have := Nat.mul_le_mul_left (l * insertUnit) cross.2
      nlinarith only [this]

theorem buildCost_bound (big : 256 ≤ j) (xs : List Point) (cap : xs.length ≤ 2^(j+1)) :
    buildCost xs (rankBudget j) ≤ exposureRate j * xs.length + (6 * insertUnit + 132) * (j+1) := by
  have pos : 0 < rankBudget j := Nat.add_pos_left (by decide) _
  have pack := packList_spec _ pos xs
  let cs := packList (rankBudget j) xs
  have card : cs.length ≤ xs.length := by
    have b := List.sum_le_sum (l := cs) (f := fun _ => 1) (g := List.length)
      (fun c hc => (pack.2 c hc).1)
    simpa [cs, ← List.length_flatten, pack.1] using b
  have batch := batch_bound big (l := 1) (by simpa using packList_len_mul_le pos xs)
    (log_bound (j := j) (card.trans cap)) (n := cs.length) (k := xs.length)
  change 315 * xs.length + cs.length * _ + 132 ≤ _
  unfold exposureRate
  nlinarith only [batch]

theorem eraseWork_bound (big : 256 ≤ j) {tr S p} (base : ℕ)
    (valid : Represents tr S (rankBudget j)) (cap : S.card ≤ 2^(j+1)) :
    let xs := JoinDelete.newlyVisible S (S.erase p)
    let patch := issuedPatch tr base (rankBudget j) S p
    eraseWork tr patch xs ≤ exposureRate j * xs.length + deleteRate * (j+1) := by
  intro xs patch
  have pos : 0 < rankBudget j := Nat.add_pos_left (by decide) _
  by_cases hit : p ∈ UpperChain S
  · let z := (Catalog.update tr base (rankBudget j) p xs).ret
    have some : patch = .some z := ite_eq_left hit
    obtain ⟨after, ⟨L, R, before, result, _⟩, retired, _, _, births, _⟩ :=
      Catalog.update_ok tr S _ base pos valid p hit xs rfl
    have small := packed_bound valid before
    have made := packed_bound after result
    have old := content_bound valid cap
    have new := content_bound after ((Finset.card_le_card (Finset.erase_subset p S)).trans cap)
    have batch := batch_bound big births new
    have h := (rank_cross big).2
    rw [Nat.add_mul, Nat.one_mul] at h
    have gone : totalPts (z.retired.map Piece.points) ≤ 36*j :=
      small.trans (by have := Nat.mul_le_mul_right (rankBudget j) retired; omega)
    have issued : totalPts (z.born.map Piece.points) ≤ 2*xs.length + 84*j :=
      made.trans (by omega)
    have del := Nat.mul_le_mul_left (3 * deletionRate + 22)
      (show 2 * ((content tr).length+1).log2 + 3 ≤ 9 * (j+1) by omega)
    rw [some]
    dsimp only [eraseWork, Option.map_some, Option.getD_some, patchWork, exposureRate, deleteRate]
    change z.born.length * (insertionRate * (2 * ((content z.tree).length+1).log2 + 3) + 250) ≤ _ at batch
    nlinarith only [batch, gone, issued, del]
  · have no : patch = none := ite_eq_right hit
    rw [no]
    dsimp only [eraseWork, Option.map_none, Option.getD_none, exposureRate, deleteRate]
    rw [Nat.add_mul, Nat.add_mul _ 32000]
    omega

def blockPotential (J : PhysJoinDelete M) (j phi : ℕ) (S : Finset Point) :=
  phi + (J.C + exposureRate j) * hidden S

/-- The price of the J call and the local journal, including freeing all
packet cells, is paid by one and the same hidden-vertex potential. -/
theorem deleteBudget12 (J : PhysJoinDelete M) (big : 256 ≤ j) {tr S p} (base : ℕ)
    (valid : Represents tr S (rankBudget j)) (cap : S.card ≤ 2^(j+1)) (live : p ∈ S)
    {work before after : ℕ}
    (price : work + after ≤ before + J.C * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) + 4) :
    let xs := JoinDelete.newlyVisible S (S.erase p)
    let patch := issuedPatch tr base (rankBudget j) S p
    work + eraseWork tr patch xs + blockPotential J j after (S.erase p) ≤
      blockPotential J j before S + (deleteRate + J.C + 4) * (j+1) := by
  intro xs patch
  have d := Nat.mul_le_mul_left (J.C + exposureRate j) (hidden_delete live)
  have w := eraseWork_bound big (p := p) base valid cap
  dsimp only at w
  unfold blockPotential
  dsimp only [xs, patch]
  nlinarith only [d, w, price]

end Cost


section BlockEdit
variable (J : PhysJoinDelete M)
abbrev UpdateRegs := J.regs + 1 + 48
abbrev UpdateStore := PointerMachine.Store (UpdateRegs J) 12
def editBank : Fin 48 ↪ Fin (UpdateRegs J) :=
  ⟨Fin.natAdd (J.regs + 1), by intro i k e; simpa [Fin.ext_iff] using e⟩
def inputReg (i : Fin 10) : Fin (UpdateRegs J) := Fin.castAdd 48 (Fin.castAdd 1 (port J i))
abbrev deskOf (s : UpdateStore J) := RegisterMap.gather (editBank J) s

@[simp] theorem edit_ne_input (i k) : editBank J i ≠ inputReg J k := by
  intro e; have := congrArg Fin.val e
  simp [editBank, inputReg, port] at this
  have := J.hregs
  omega

@[simp] theorem input_ne_edit (k i) : inputReg J k ≠ editBank J i := (edit_ne_input J i k).symm

def acceptDeletion : Script (UpdateRegs J) 12 :=
  let e := editBank J
  ops [.assignment (.copy (inputReg J 0) (e 10)), .assignment (.copy (inputReg J 1) (e 47)),
    .assignment (.clear (e 4)), .assignment (.clear (e 5)), .assignment (.clear (e 45)),
    .assignment (.clear (e 46)), .assignment (.constant 1 (e 44))]

def eraseBlock12 : Routine (UpdateRegs J) 12 :=
  .seq (editBank J 44) ((delete12 J).bank 48)
    (.seq (editBank J 44) ((acceptDeletion J).code (editBank J 44))
      (RegisterMap.program eraseJournal12 (editBank J)))

private theorem arrangeDelete {a p o t f : Rows 12}
    (ap : a.Disjoint p) (sep : (a ∪ p).Disjoint (o ∪ (t ∪ f)))
    (ot : o.Disjoint (t ∪ f)) (tf : t.Disjoint f) :
    a ∪ p ∪ (o ∪ (t ∪ f)) = o ∪ (t ∪ (p ∪ (a ∪ f))) ∧
    o.Disjoint (t ∪ (p ∪ (a ∪ f))) ∧ t.Disjoint (p ∪ (a ∪ f)) ∧ p.Disjoint (a ∪ f) ∧ a.Disjoint f := by
  obtain ⟨ao, atf⟩ := rows_disjoint_union_right.mp sep
  obtain ⟨at', _⟩ := rows_disjoint_union_right.mp atf
  refine ⟨?_, ?_⟩
  · rw [← rows_union_assoc (a ∪ p) o, rows_union_comm ao, rows_union_assoc,
      ← rows_union_assoc (a ∪ p) t, rows_union_comm at', rows_union_assoc,
      rows_union_comm ap, rows_union_assoc]
  · simp only [rows_disjoint_union_left, rows_disjoint_union_right] at sep ot ⊢
    exact ⟨⟨ot.1, rows_disjoint_comm sep.1.2, rows_disjoint_comm sep.1.1, ot.2⟩,
      ⟨rows_disjoint_comm sep.2.1.2, rows_disjoint_comm sep.2.1.1, tf⟩,
      ⟨rows_disjoint_comm ap, sep.2.2.2⟩, sep.2.2.1⟩

/-- The block-local part of erase. The caller supplies the root and handle
in the J bank, and the chunk roots, width and target ticket in the edit bank.
The frame need not itself be closed. -/
theorem eraseBlock12_runs (u : UpdateStore J) (v : Slot j) (tr : Catalog.Tree) (base : ℕ)
    {f : Rows 12} {p : Point}
    (big : 256 ≤ j) (cap : v.live.card ≤ 2^(j+1)) (mem : p ∈ v.live)
    (valid : Represents tr v.live (rankBudget j)) (matchTree : v.chunks = content tr)
    (stored : Slot.Stored J b tk tickets.keys v)
    (eq : u.heap = v.blockRows ∪ (v.chunkRows ∪ (tickets ∪ f)))
    (sep : v.blockRows.Disjoint (v.chunkRows ∪ (tickets ∪ f)))
    (ot : v.chunkRows.Disjoint (tickets ∪ f)) (tf : tickets.Disjoint f)
    (safe : CallSafe12 (R := J.regs) (u.base (K := 48)))
    (dir : DirStored10 (ticketDir b tk) (Barrier.projectN 2 (v.chunkRows ∪ (tickets ∪ f))) v.hist)
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (root : u.reg (inputReg J 9) = .ptr v.root) (handle : u.reg (inputReg J 0) = .ptr (v.handle p))
    (rb : u.reg (editBank J 0) = v.rb) (first : u.reg (editBank J 1) = v.first)
    (last : u.reg (editBank J 2) = v.last) (width : u.reg (editBank J 3) = .scalar (rankBudget j))
    (target : u.reg (editBank J 11) = .ptr (tk (b.tag p))) :
    let patch := issuedPatch tr base (rankBudget j) v.live p
    let tr' := (patch.map Patch.tree).getD tr
    let peak := max (u.size + 1) (J.C * (1 + v.weight) + (v.chunkRows ∪ (tickets ∪ f)).keys.card + 1)
    ∃ t, ∃ v' : Slot j, ∃ c work,
      (eraseBlock12 J).Runs u t work (peak + erasePeak patch) ∧
      work + blockPotential J j v'.phi v'.live ≤
        blockPotential J j v.phi v.live + (deleteRate + J.C + 25) * (j+1) ∧
      t.heap = c ∪ (v'.chunkRows ∪ (tickets ∪ (v'.blockRows ∪ f))) ∧
      c.Disjoint (v'.chunkRows ∪ (tickets ∪ (v'.blockRows ∪ f))) ∧
      v'.chunkRows.Disjoint (tickets ∪ (v'.blockRows ∪ f)) ∧ v'.blockRows.Disjoint (tickets ∪ f) ∧
      Slot.Stored J b tk tickets.keys v' ∧ v'.addr = v.addr ∧ v'.route = v.route ∧
      v'.root = v.root ∧ v'.handle = v.handle ∧ v'.weight = v.weight ∧ v'.hist ⊆ v.hist ∧
      v'.live = v.live.erase p ∧ v'.chunks = content tr' ∧ Represents tr' v'.live (rankBudget j) ∧
      (deskOf J t).reg 0 = v'.rb ∧ (deskOf J t).reg 1 = v'.first ∧ (deskOf J t).reg 2 = v'.last ∧
      (deskOf J t).reg 11 = .ptr (tk (b.tag p)) ∧
      Calls12 tk b tickets c (deskOf J t) (eraseJournal b p patch) ∧ c.keys.card = eraseRows patch := by
  intro patch tr' peak
  obtain ⟨block, tree, _, pos, hist⟩ := stored
  have dom : ∀ q ∈ v.live, q ∈ b.domain := fun q m => (hist q (J.live_sub_hist block m)).1
  obtain ⟨w, a, pkt, H', phi, work, ids, del, heap, apart, ap, keys, nd, _, sub, block', miss, seen, pay⟩ :=
    delete12_runs J (u.base (K := 48)) safe block mem eq sep dir root handle
  have call := Routine.bank_runs _ (u.extra (K := 48)) del
  rw [PointerMachine.Store.extend_base] at call
  let x := w.extend (u.extra (K := 48))
  let e := editBank J
  let y := ((((((x.put (e 10) (w.base.reg (port J 0))).put (e 47) (w.base.reg (port J 1))).put
    (e 4) .nil).put (e 5) .nil).put (e 45) .nil).put (e 46) .nil).put (e 44) (.scalar 1)
  have arg (i) : x.reg (inputReg J i) = w.base.reg (port J i) := by
    simp [x, Store.extend, inputReg, Store.base]
  have keep (i) : x.reg (e i) = u.reg (editBank J i) := by
    simp [x, Store.extend, e, editBank, Store.extra]
  have ev : (acceptDeletion J).exec x = some y := by
    simp [acceptDeletion, ops, Script.exec, Atom.exec, Assignment.eval, y, e, Store.put, arg]
  have load := ((acceptDeletion J).sound (e 44) ev).1
  obtain ⟨arrange, ofr, tf', pf, af⟩ := arrangeDelete ap apart ot tf
  let d := deskOf J y
  have regs (i : Fin 48) : d.reg i =
      if i = 44 then .scalar 1 else if i = 46 then .nil else if i = 45 then .nil else
      if i = 5 then .nil else if i = 4 then .nil else if i = 47 then w.base.reg (port J 1)
      else if i = 10 then w.base.reg (port J 0) else u.reg (editBank J i) := by
    change y.reg (e i) = _
    simp [y, Store.put, Function.update_apply, keep, e.injective.eq_iff]
  have start : EditTree tk b tickets v.chunkRows d (content tr) := by
    unfold EditTree; simp [regs, rb, first, last, ← matchTree]; exact tree
  have empty : Calls12 tk b tickets ∅ d [] := Calls12.empty d (by simp [regs]) (by simp [regs]) (by simp [regs])
  have posH : 0 < rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨z, o, c, journal, out, cf, of', tree', valid', calls, card, _, _, target'⟩ :=
    eraseJournal12_runs d base posH valid mem dom (heap.trans arrange) ofr tf' pf start cl pts empty
      (by simp [regs, target]) (by simp [regs, width]) (by simp [regs]) (by simp [regs])
      (by simpa [regs] using miss) keys nd (by simpa [regs] using seen)
  have step := RegisterMap.runs eraseJournal12 (editBank J) y.reg journal
  change (RegisterMap.program _ _).Runs (RegisterMap.store (editBank J) y.reg (deskOf J y)) _ _ _ at step
  unfold deskOf at step
  rw [RegisterMap.store_gather] at step
  let t := RegisterMap.store (editBank J) y.reg z
  have desk : deskOf J t = z := RegisterMap.gather_store ..
  let v' := { v with
    hist := H', live := v.live.erase p, phi := phi, rb := z.reg 0,
    first := z.reg 1, last := z.reg 2, chunks := content tr', blockRows := a, chunkRows := o }
  have paid := deleteBudget12 J big base valid cap mem pay
  have run := Routine.seq_runs (e 44) call (Routine.seq_runs (e 44) load step)
  have atf := (rows_disjoint_union_right.mp (rows_disjoint_union_left.mp apart).1).2
  refine ⟨t, v', c, _, run.mono le_rfl ?_, ?_, out, cf, of', atf,
    ⟨block', tree', valid'.1, pos, fun q m => hist q (sub m)⟩,
    rfl, rfl, rfl, rfl, rfl, sub, rfl, rfl, valid', ?_⟩
  · have xsz : x.size ≤ peak := call.output_size
    have dsz : d.size = x.size := rfl
    change max peak (max x.size (d.size + erasePeak patch)) ≤ _
    omega
  · simp only [acceptDeletion, ops, Script.cost, v']
    dsimp only at paid
    rw [Nat.add_mul (deleteRate + J.C) 25]
    rw [Nat.add_mul (deleteRate + J.C) 4] at paid
    omega
  · rw [desk]; exact ⟨rfl, rfl, rfl, target'.trans (by simp [regs, target]), calls, card⟩
end BlockEdit


section Birth

theorem built_content (base : ℕ) {h : ℕ} (pos : 0 < h) (S : Finset Point) :
    let z := (Catalog.build base h (UpperChain S)).ret
    content z.tree = packList h (UpperChain S) ∧ z.born.map Piece.points = packList h (UpperChain S) := by
  intro z
  have seq : sequence z.tree = z.born := (build_ok base h S pos _ rfl).2.1
  have made : z.born.map Piece.points = packList h (UpperChain S) :=
    (pieces_spec base _ fun d hd => List.ne_nil_of_length_pos ((packList_spec h pos (UpperChain S)).2 d hd).1).1
  exact ⟨by rw [content, seq, made], made⟩

def openChain12 : Script 48 12 := ops [.read 9 0 10]
def birth12 : Routine 48 12 := .seq 44 (openChain12.code 44) buildPublish12

def birthCall (b : TicketBook) (gone : List ℕ) (z : Patch) : RecordKeys.Call :=
  .publish gone ((symbolicReports none none z.born).map (RecordKeys.Report.named b.tag))

theorem birth12_runs (u : EditStore) {a block f : Rows 12} {cs gone} {h : ℕ} (base : ℕ)
    {root hand hist live weight phi}
    (pos : 0 < h) (eq : u.heap = a ∪ (tickets ∪ (block ∪ f))) (sep : a.Disjoint (tickets ∪ (block ∪ f)))
    (tf : tickets.Disjoint (block ∪ f)) (calls : Calls12 tk b tickets a u cs)
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (domain : ∀ q ∈ live, q ∈ b.domain)
    (rep : Block12 J (ticketDir b tk) root hand hist live weight phi block)
    (arg : u.reg 9 = .ptr root) (width : u.reg 3 = .scalar h) (zero : u.reg 4 = .nil)
    (old : TkList12 tk a (u.reg 6) gone) (inside : ∀ i ∈ gone, i ∈ Finset.range b.next) :
    let xs := UpperChain live
    let z := (Catalog.build base h xs).ret
    ∃ t o c, birth12.Runs u t (buildCost xs h + 4)
        (u.size + 6 * xs.length + 3 * (content z.tree).length + 5) ∧
      t.heap = c ∪ (o ∪ (tickets ∪ (block ∪ f))) ∧ c.Disjoint (o ∪ (tickets ∪ (block ∪ f))) ∧
      o.Disjoint (tickets ∪ (block ∪ f)) ∧ EditTree tk b tickets o t (content z.tree) ∧
      Calls12 tk b tickets c t (cs ++ [birthCall b gone z]) ∧
      c.keys.card = a.keys.card + 3 * (xs.length + (content z.tree).length) + 1 ∧
      t.reg 3 = .scalar h ∧ t.reg 4 = .nil := by
  intro xs z
  obtain ⟨r, lookup, ids, _, packet⟩ := J.root_chain rep
  rw [Barrier.projectN_lookup] at lookup
  obtain ⟨row, read, rfl⟩ := Option.map_eq_some_iff.mp lookup
  have sub (i rr) (rd : block.lookup i = some rr) : (tickets ∪ (block ∪ f)).lookup i = some rr := by
    have m := Finmap.mem_of_lookup_eq_some rd
    rw [Finmap.lookup_union_right (fun h => tf _ h (Finmap.mem_union.mpr (.inl m))),
      Finmap.lookup_union_left m, rd]
  have rd : u.heap.lookup root = some row := by
    have m := sub _ _ read
    rw [eq, Finmap.lookup_union_right (fun h => sep _ h (Finmap.mem_of_lookup_eq_some m)), m]
  let v := u.put 10 (row 0)
  have ev : openChain12.exec u = some v := by
    simp [openChain12, ops, Script.exec, Atom.exec, arg, rd, v]
  have dom : ∀ q ∈ xs, q ∈ b.domain := fun _ m => vertex_domain domain m
  have src : PointList12 tk (issuedTag b) (tickets ∪ (block ∪ f)) (v.reg 10) xs := by
    rw [show v.reg 10 = row 0 by simp [v, Store.put]]
    exact (packetPointsIssued packet dom).mono sub
  have cv : Calls12 tk b tickets a v cs := by
    obtain ⟨⟨order, pool⟩, ⟨addrs, chain⟩⟩ := calls
    exact ⟨⟨order, by simpa [v, Store.put] using pool⟩, ⟨addrs, by simpa [v, Store.put] using chain⟩⟩
  have ov : TkList12 tk a (v.reg 6) gone := by simpa [v, Store.put] using old
  obtain ⟨t, o, c, step, heap, dc, d, tree, journal, size, width', zero'⟩ :=
    buildPublish12_runs v pos eq sep tf cv cl pts dom (List.pairwise_map.mpr (upperChain_increasing live))
      src (by simpa [v, Store.put] using width) (by simpa [v, Store.put] using zero) ov inside
  obtain ⟨seq, made⟩ := built_content base pos live
  change content z.tree = packList h xs at seq
  change z.born.map Piece.points = packList h xs at made
  rw [seq, birthCall, symbolicReports, made]
  refine ⟨t, o, c, (Routine.seq_runs 44 (openChain12.sound 44 ev).1 step).mono ?_ ?_, heap, dc, d,
    tree, journal, size, width', zero'⟩
  · simp only [openChain12, ops, Script.cost]; omega
  · have : v.size = u.size := rfl
    omega
end Birth


section Singleton
variable (J : PhysJoinDelete M)

def acceptSeed : Script (UpdateRegs J) 12 :=
  let e := editBank J
  ops [.assignment (.copy (inputReg J 9) (e 9)), .assignment (.clear (e 4)),
    .assignment (.clear (e 5)), .assignment (.clear (e 6)), .assignment (.clear (e 7)),
    .assignment (.clear (e 45)), .assignment (.clear (e 46))]

def seedBlock12 : Routine (UpdateRegs J) 12 :=
  .seq (editBank J 44) ((makeSet12 J).bank 48)
    (.seq (editBank J 44) ((acceptSeed J).code (editBank J 44))
      (RegisterMap.program birth12 (editBank J)))

def seedRate := J.C + 8 * insertUnit + 900

theorem seedBlock12_runs (u : UpdateStore J) (p : Point) (base : ℕ) {f : Rows 12}
    (big : 256 ≤ j) (known : p ∈ b.domain)
    (eq : u.heap = tickets ∪ f) (tf : tickets.Disjoint f)
    (safe : CallSafe12 (R := J.regs) (u.base (K := 48)))
    (dir : DirStored10 (ticketDir b tk) (Barrier.projectN 2 u.heap) {p})
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (arg : u.reg (inputReg J 0) = .ptr (tk (b.tag p)))
    (width : u.reg (editBank J 3) = .scalar (rankBudget j)) :
    let z := (Catalog.build base (rankBudget j) [p]).ret
    ∃ t a o c root handle phi work,
      (seedBlock12 J).Runs u t work (J.C + u.size + 15) ∧
      work + blockPotential J j phi {p} ≤ seedRate J * (j+1) ∧
      t.heap = c ∪ (o ∪ (tickets ∪ (a ∪ f))) ∧
      c.Disjoint (o ∪ (tickets ∪ (a ∪ f))) ∧ o.Disjoint (tickets ∪ (a ∪ f)) ∧ a.Disjoint (tickets ∪ f) ∧
      Block12 J (ticketDir b tk) root (fun _ => handle) {p} {p} 1 phi a ∧
      t.reg (inputReg J 9) = .ptr root ∧ t.reg (inputReg J 8) = .ptr handle ∧
      EditTree tk b tickets o (deskOf J t) (content z.tree) ∧ Represents z.tree {p} (rankBudget j) ∧
      Calls12 tk b tickets c (deskOf J t) [birthCall b [] z] ∧
      c.keys.card = 3 * (1 + (content z.tree).length) + 1 ∧
      (deskOf J t).reg 3 = .scalar (rankBudget j) ∧ (deskOf J t).reg 4 = .nil := by
  intro z
  obtain ⟨w, a, root, handle, phi, work, mk, heap, apart, rr, rh, block, pay⟩ :=
    makeSet12_runs J _ safe (ticketDir b tk) p dir arg
  have call := Routine.bank_runs _ (u.extra (K := 48)) mk
  rw [PointerMachine.Store.extend_base] at call
  let x := w.extend (u.extra (K := 48))
  let e := editBank J
  let y := ((((((x.put (e 9) (.ptr root)).put (e 4) .nil).put (e 5) .nil).put (e 6) .nil).put
    (e 7) .nil).put (e 45) .nil).put (e 46) .nil
  have arg' (i) : x.reg (inputReg J i) = w.base.reg (port J i) := by
    simp [x, Store.extend, inputReg, Store.base]
  have keep (i) : x.reg (e i) = u.reg (editBank J i) := by
    simp [x, Store.extend, e, editBank, Store.extra]
  have ev : (acceptSeed J).exec x = some y := by
    simp [acceptSeed, ops, Script.exec, Atom.exec, Assignment.eval, y, e, Store.put, arg', rr]
  have load := ((acceptSeed J).sound (e 44) ev).1
  change w.heap = a ∪ u.heap at heap
  change a.Disjoint u.heap at apart
  rw [eq] at heap apart
  obtain ⟨at', _⟩ := rows_disjoint_union_right.mp apart
  let d := deskOf J y
  have start : d.heap = ∅ ∪ (tickets ∪ (a ∪ f)) := by
    change w.heap = _
    rw [heap, Finmap.empty_union, ← rows_union_assoc, rows_union_comm at', rows_union_assoc]
  have regs (i : Fin 48) : d.reg i =
      if i = 46 then .nil else if i = 45 then .nil else if i = 7 then .nil else if i = 6 then .nil else
      if i = 5 then .nil else if i = 4 then .nil else if i = 9 then .ptr root else u.reg (editBank J i) := by
    change y.reg (e i) = _
    simp [y, Store.put, Function.update_apply, keep, e.injective.eq_iff]
  have empty : Calls12 tk b tickets ∅ d [] := Calls12.empty d (by simp [regs]) (by simp [regs]) (by simp [regs])
  have pos : 0 < rankBudget j := Nat.add_pos_left (by decide) _
  have old : TkList12 tk ∅ (d.reg 6) [] := by simp [TkList12, regs]
  obtain ⟨v, o, c, born, out, cf, of', tree, calls, card, width', nil⟩ :=
    birth12_runs d base pos start (fun _ m => (Finmap.notMem_empty m).elim)
      (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm at', tf⟩) empty cl pts
      (by simpa using known) block (by simp [regs]) (by simp [regs, width]) (by simp [regs]) old (by simp)
  rw [single_chain] at born tree calls card
  have step := RegisterMap.runs birth12 (editBank J) y.reg born
  change (RegisterMap.program _ _).Runs (RegisterMap.store (editBank J) y.reg (deskOf J y)) _ _ _ at step
  unfold deskOf at step
  rw [RegisterMap.store_gather] at step
  let t := RegisterMap.store (editBank J) y.reg v
  have desk : deskOf J t = v := RegisterMap.gather_store ..
  have keepJ (i) : t.reg (inputReg J i) = w.base.reg (port J i) := by
    change RegisterMap.words (editBank J) y.reg v.reg _ = _
    rw [RegisterMap.outside _ _ _ (fun k => edit_ne_input J k i)]
    simp [y, e, Store.put, arg']
  have valid : Represents z.tree {p} (rankBudget j) := (build_ok base _ _ pos [p] (single_chain p).symm).1
  have run := Routine.seq_runs (e 44) call (Routine.seq_runs (e 44) load step)
  refine ⟨t, a, o, c, root, handle, phi, _, run.mono le_rfl ?_, ?_, out, cf, of', apart,
    block, (keepJ 9).trans rr, (keepJ 8).trans rh, ?_⟩
  · have size : x.size ≤ J.C + u.size + 1 := call.output_size
    have count := count_le_points (sequence z.tree)
    have flat : (sequence z.tree).flatMap Piece.points = [p] := valid.1.trans (single_chain p)
    rw [flat, List.length_singleton] at count
    have n : (content z.tree).length ≤ 1 := by rw [content, List.length_map]; exact count
    change max (J.C + u.size + 1) (max x.size (x.size + 6*1 + 3 * (content z.tree).length + 5)) ≤ _
    omega
  · have bound := buildCost_bound big [p] (by simp; exact Nat.one_le_pow _ _ (by decide))
    have l : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self _ _)
    have price := Nat.mul_le_mul_left insertUnit l
    simp only [acceptSeed, ops, Script.cost, blockPotential, ChainTree.hidden, single_chain, Finset.card_singleton,
      List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.add_zero, seedRate]
    simp only [exposureRate, List.length_singleton, Nat.mul_one] at bound
    nlinarith only [bound, price, pay]
  · rw [desk]
    exact ⟨tree, valid, calls, by simpa using card, width', nil⟩
end Singleton


open Tournament in
theorem erasure_journal_eq {i c} (z : Catalog.Frame.Erasure s i c) (b : TicketBook) :
    let patch := issuedPatch (s.chunks.get c.slot) s.fresh (rankBudget j)
      (s.epoch.head.blocks.get c.slot).lines c.line
    z.data.patch = patch ∧ eraseJournal b c.line patch =
      (z.data.symbolic b.tag).map (RecordKeys.Call.named b.tag) := by
  intro patch
  have origin := (remove_origin hs s.store (rankBudget j) s.epoch.valid.2.2 i z.data z.returned).2.2.1
  dsimp only [Catalog.Frame.store] at origin
  rw [z.slot, z.line, z.exposed] at origin
  have eq : z.data.patch = patch := by
    rw [origin]
    dsimp only [patch, issuedPatch]
    simp only [z.hit]
  exact ⟨eq, by rw [← eq, ← z.line, eraseJournal_eq]⟩

theorem addition_journal_eq {p} (z : Catalog.Frame.Addition s p) (b : TicketBook) :
    (z.data.symbolic b.tag).map (RecordKeys.Call.named b.tag) =
      birthCall b [] (Catalog.build s.fresh (rankBudget j) [p]).ret ::
        z.data.joins.map (fun a => birthCall b (Maintenance.retiredHandles b.tag a) a.issued) := by
  have origin := (add_origin hs s.store (degree j) (rankBudget j) p z.data z.returned).2.2.1
  simp only [Added.symbolic, origin, List.map_cons, List.map_map]
  rfl



section Retire

theorem treeSlice {o : Rows 12} {keys rb first last cs tag}
    (h : ChunkTreeRep12 tk tag keys rb first last cs o) :
    ChunkSlice12 tk tag o .nil first cs := by
  obtain ⟨rb', ch, pt, _, es, rfl, rc, rp, cp, rfl, _, _, dll, _⟩ := h
  have sl := dll.slice_self cp (by simp)
  have eq : (if es = [] then Word.nil else first) = first := by
    split
    · next e => subst es; exact dll.2.2.1.symm
    · rfl
  rw [eq] at sl
  rw [rows_union_assoc]
  have sep := rows_disjoint_union_right.mpr ⟨rc, rp⟩
  exact sl.mono fun i r rd => by
    rw [Finmap.lookup_union_right (fun m => sep _ m (Finmap.mem_of_lookup_eq_some rd)), rd]

/-- While appending to the gone list, the previous calls occupy a frozen
subheap. The current tail is outside that subheap and may be linked. -/
structure Retiring (tk : ℕ → ℕ) (b : TicketBook) (tickets frozen a : Rows 12) (u : EditStore)
    (cs : List RecordKeys.Call) (gone : List ℕ) : Prop where
  pool : ∃ order, CallPool12 tickets a (u.reg 5) order
  journal : ∃ ids, CallChain12 tk (Finset.range b.next) b.tag tickets frozen ids (u.reg 45) (u.reg 46) cs
  sub : ∀ i r, frozen.lookup i = some r → a.lookup i = some r
  acc : ∃ ids, TkChain12 tk a ids (u.reg 6) (u.reg 7) gone ∧ ∀ i ∈ ids, i ∉ frozen.keys
  valid : ∀ i ∈ gone, i ∈ Finset.range b.next

theorem Retiring.start {a u cs} (h : Calls12 tk b tickets a u cs) (hd : u.reg 6 = .nil)
    (tl : u.reg 7 = .nil) : Retiring tk b tickets a a u cs [] :=
  ⟨h.pool, h.chain, fun _ _ m => m, ⟨[], ⟨hd, tl⟩, by simp⟩, by simp⟩

theorem Retiring.done {a frozen u cs gone} (h : Retiring tk b tickets frozen a u cs gone) :
    Calls12 tk b tickets a u cs ∧ TkList12 tk a (u.reg 6) gone := by
  obtain ⟨ids, chain⟩ := h.journal
  obtain ⟨_, acc, _⟩ := h.acc
  exact ⟨⟨h.pool, ids, chain.mono h.sub⟩, acc.toList⟩

def retireStart : Script 48 12 := ops [.assignment (.copy 1 12), .assignment (.clear 13)]
def retireTree12 : Routine 48 12 :=
  .seq 44 (retireStart.code 44)
    (.seq 44 (retireChunkDLL12 12 13 6 7 5 4 14 15 16 17 18)
      (freeChunkTree12 0 1 14 15 16 4 17 18))

theorem retireTree12_runs (u : EditStore) {a o f frozen : Rows 12} {cs gone chunks}
    (eq : u.heap = a ∪ (o ∪ f)) (sep : a.Disjoint (o ∪ f)) (ofr : o.Disjoint f)
    (tree : EditTree tk b tickets o u chunks) (acc : Retiring tk b tickets frozen a u cs gone)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (domain : ∀ q ∈ chunks.flatten, q ∈ b.domain) (zero : u.reg 4 = .nil) :
    ∃ t c, retireTree12.Runs u t (39 * totalPts chunks + 86 * chunks.length + 34)
        (u.size + totalPts chunks) ∧
      t.heap = c ∪ f ∧ c.Disjoint f ∧ c.keys.card = a.keys.card + totalPts chunks ∧
      Retiring tk b tickets frozen c t cs (gone ++ chunks.flatten.map b.tag) ∧
      ∀ i : Fin 48, i ≠ 0 → i ≠ 1 → i ≠ 5 → i ≠ 6 → i ≠ 7 → (i.val < 12 ∨ 18 < i.val) → t.reg i = u.reg i := by
  obtain ⟨⟨_, pool⟩, ⟨ids, journal⟩, sub, ⟨_, chain, free⟩, valid⟩ := acc
  have incl : frozen.keys ⊆ a.keys := by
    intro i m
    obtain ⟨_, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sub _ _ rd))
  let x := (u.put 12 (u.reg 1)).put 13 .nil
  have ev : retireStart.exec u = some x := rfl
  have xreg (i : Fin 48) (n : i ≠ 12) (m : i ≠ 13) : x.reg i = u.reg i := by
    simp [x, Store.put, n, m]
  have slice : ChunkSlice12 tk (issuedTag b) (o ∪ f) .nil (x.reg 12) chunks := by
    rw [show x.reg 12 = u.reg 1 by simp [x, Store.put]]
    exact (treeSlice tree).mono fun i r rd => by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have ok : ∀ c ∈ chunks, ∀ p ∈ c, issuedTag b p ∈ Finset.range b.next :=
    fun c hc p hp => issuedTag_mem.mpr (domain p (List.mem_flatten.mpr ⟨c, hc, hp⟩))
  obtain ⟨y, c, order, addrs, _, copy, pay, heap, dis, pool', size, same, fresh, chain', keep⟩ :=
    retireChunkDLL12_runs (show ([12, 13, 6, 7, 5, 4, 14, 15, 16, 17, 18] : List (Fin 48)).Nodup by decide)
      x frozen.keys eq sep pts (by simpa [x, Store.put] using pool) incl free
      (by simp [x, Store.put]) (by simp [x, Store.put, zero]) slice ok (by simpa [x, Store.put] using chain)
  have held (i : Fin 48) (n5 : i ≠ 5) (n6 : i ≠ 6) (n7 : i ≠ 7) (n : i.val < 12 ∨ 18 < i.val) :
      y.reg i = u.reg i :=
    (keep i (by omega) n6 n7 n5 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (xreg i (by omega) (by omega))
  obtain ⟨co, cf⟩ := rows_disjoint_union_right.mp dis
  rw [← rows_union_assoc, rows_union_comm co, rows_union_assoc] at heap
  obtain ⟨t, _, release, price, out, fixed⟩ :=
    freeChunkTree12_runs (show ([0, 1, 14, 15, 16, 4, 17, 18] : List (Fin 48)).Nodup by decide)
      y heap (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm co, ofr⟩) tree
      (held 0 (by decide) (by decide) (by decide) (by decide))
      (held 1 (by decide) (by decide) (by decide) (by decide))
      ((held 4 (by decide) (by decide) (by decide) (by decide)).trans zero)
  have k (i : Fin 48) (h : i.val < 12 ∨ 18 < i.val) (n0 : i ≠ 0) (n1 : i ≠ 1) :
      t.reg i = y.reg i := fixed i n0 n1 (by omega) (by omega) (by omega) (by omega)
  have tags : chunks.flatten.map (issuedTag b) = chunks.flatten.map b.tag :=
    List.map_congr_left fun p m => issuedTag_eq (domain p m)
  rw [tags] at chain'
  have run := Routine.seq_runs 44 (retireStart.sound 44 ev).1 (Routine.seq_runs 44 copy release)
  refine ⟨t, c, run.mono ?_ ?_, out, cf, size, ⟨⟨order, ?_⟩, ⟨ids, ?_⟩, ?_, ⟨addrs, ?_, fresh⟩, ?_⟩,
    fun i n0 n1 n5 n6 n7 n => (k i n n0 n1).trans (held i n5 n6 n7 n)⟩
  · simp only [retireStart, ops, Script.cost]; omega
  · have sx : x.size = u.size := rfl
    have := copy.output_size
    omega
  · rw [k 5 (by decide) (by decide) (by decide)]; exact pool'
  · rw [k 45 (by decide) (by decide) (by decide), k 46 (by decide) (by decide) (by decide),
      held 45 (by decide) (by decide) (by decide) (by decide), held 46 (by decide) (by decide) (by decide) (by decide)]
    exact journal
  · intro i r rd
    rw [same i (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)), sub i r rd]
  · rw [k 6 (by decide) (by decide) (by decide), k 7 (by decide) (by decide) (by decide)]; exact chain'
  · intro i m
    rcases List.mem_append.mp m with old | new
    · exact valid i old
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp new
    exact Finset.mem_range.mpr (b.named (domain p hp)).1
end Retire


section Reticket
variable {other : Rows 12}

private theorem point_move (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {i r}
    (pt : PointAt12 tickets i r) : PointAt12 other i r := by
  obtain ⟨row, rd, x, y, z⟩ := pt
  have e := congrArg (fun a => a.lookup i) eq
  rw [Barrier.projectN_lookup, Barrier.projectN_lookup, rd] at e
  obtain ⟨row', read, same⟩ := Option.map_eq_some_iff.mp e
  exact ⟨row', read, (congrFun same 0).trans x, (congrFun same 1).trans y, (congrFun same 3).trans z⟩

private theorem key_move (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {c i k}
    (a : KeyOwned12 tickets c i k) : KeyOwned12 other c i k := by
  obtain ⟨r, rd, x, y, z, w, l, m, n, o, f, h⟩ := a
  refine ⟨r, rd, x, y, z, w, l, m, n, o, f, ?_⟩
  cases k with
  | zero | bottom | top => exact h
  | crossing _ _ _ =>
    obtain ⟨p, q, rp, rq, hp, hq⟩ := h
    exact ⟨p, q, rp, rq, point_move eq hp, point_move eq hq⟩

private theorem arcs_move (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {c w lines tag as}
    (a : ArcListOwned12 tk lines tag tickets c w as) : ArcListOwned12 tk lines tag other c w as := by
  induction as generalizing w with
  | nil => exact a
  | cons arc rest ih =>
    obtain ⟨i, r, l, h, n, ptr, rd, x, y, z, t, k, m, kl, kh, vl, vh, tail⟩ := a
    exact ⟨i, r, l, h, n, ptr, rd, x, y, z, t, k, m, key_move eq kl, key_move eq kh, vl, vh, ih tail⟩

private theorem reports_move (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {c w lines tag rs}
    (a : ReportListOwned12 tk lines tag tickets c w rs) : ReportListOwned12 tk lines tag other c w rs := by
  induction rs generalizing w with
  | nil => exact a
  | cons r rest ih =>
    obtain ⟨i, row, lo, hi, arcs, next, ptr, rd, x, y, z, n, k, kl, kh, vl, vh, items, tail⟩ := a
    exact ⟨i, row, lo, hi, arcs, next, ptr, rd, x, y, z, n, k, key_move eq kl, key_move eq kh, vl, vh,
      arcs_move eq items, ih tail⟩

private theorem cell_move (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {c row lines tag call}
    (a : CallCell12 tk lines tag tickets c row call) : CallCell12 tk lines tag other c row call := by
  cases call with
  | erase => exact a
  | publish =>
    obtain ⟨g, r, x, y, z, k, m, list, items⟩ := a
    exact ⟨g, r, x, y, z, k, m, list, reports_move eq items⟩

theorem Calls12.reticket (eq : Barrier.projectN 6 other = Barrier.projectN 6 tickets) {u c cs}
    (a : Calls12 tk b tickets c u cs) : Calls12 tk b other c u cs := by
  obtain ⟨⟨order, pool⟩, ⟨ids, chain⟩⟩ := a
  have keys : other.keys = tickets.keys := by simpa using congrArg Finmap.keys eq
  refine ⟨⟨order, pool.nodup, pool.keys, pool.head, pool.spine, by rw [keys]; exact pool.closed10⟩, ids, ?_⟩
  generalize u.reg 45 = w at chain ⊢
  induction ids generalizing w cs with
  | nil => cases cs <;> exact chain
  | cons i ids ih =>
    cases ids with
    | nil =>
      cases cs with
      | nil => exact chain
      | cons x xs =>
        cases xs with
        | nil =>
          obtain ⟨r, p, q, rd, n, cell⟩ := chain
          exact ⟨r, p, q, rd, n, cell_move eq cell⟩
        | cons => exact chain
    | cons j js =>
      cases cs with
      | nil => exact chain
      | cons x xs =>
        cases xs with
        | nil => exact chain
        | cons =>
          obtain ⟨r, nd, p, rd, n, cell, tail⟩ := chain
          exact ⟨r, nd, p, rd, n, cell_move eq cell, ih _ tail⟩

theorem Calls12.list {u c cs} (a : Calls12 tk b tickets c u cs) :
    CallList12 tk (Finset.range b.next) b.tag tickets c (u.reg 45) cs := by
  obtain ⟨_, h⟩ := a.chain
  exact h.toList
end Reticket


section Pair
variable (J : PhysJoinDelete M)

/-- Field 11 is the temporary queue link of a slot during a promotion.
The first of every consecutive pair survives. A complete pass on a power
of two slots has no odd trailing element. -/
abbrev PairRegs := J.regs + 1 + 8
abbrev PairStore := PointerMachine.Store (PairRegs J) 12
def side (i : Fin 8) : Fin (PairRegs J) := Fin.natAdd (J.regs + 1) i
def low (i : Fin (J.regs+1)) : Fin (PairRegs J) := Fin.castAdd 8 i
abbrev jPort (i : Fin 10) := low J (Fin.castAdd 1 (port J i))

@[simp] theorem side_ne_low (i k) : side J i ≠ low J k := by
  intro e; have := congrArg Fin.val e; simp [side, low] at this; omega
@[simp] theorem low_ne_side (k i) : low J k ≠ side J i := (side_ne_low J i k).symm
@[simp] theorem side_eq (i k) : side J i = side J k ↔ i = k := by simp [side, Fin.ext_iff]
@[simp] theorem low_eq (i k) : low J i = low J k ↔ i = k := by simp [low, Fin.ext_iff]

def pairRead : Script (PairRegs J) 12 :=
  let g := side J
  ops [.read (g 0) 11 (g 2), .read (g 0) 0 (jPort J 0), .read (g 2) 0 (jPort J 1),
    .read (g 2) 11 (g 3), .read (g 0) 5 (g 4), .read (g 2) 5 (g 5),
    .assignment (.arithmetic .add (g 4) (g 5) (g 4))]

def pairWrite : Script (PairRegs J) 12 :=
  let g := side J
  ops [.write (g 0) 0 (jPort J 9), .write (g 0) 5 (g 4), .write (g 0) 11 (g 3),
    .assignment (.copy (g 3) (g 0))]

def pairScratch := (List.finRange (J.regs + 1)).map (low J)
def pairStep12 : Routine (PairRegs J) 12 :=
  .seq (side J 6) ((ClearRegisters.code (pairScratch J)).code (side J 6))
    (.seq (side J 6) ((pairRead J).code (side J 6))
      (.seq (side J 6) ((join12 J).bank 8)
        (.seq (side J 6) ((pairWrite J).code (side J 6)) (Barrier.freeReg (side J 2)))))

def pairPass12 : Routine (PairRegs J) 12 :=
  .repeatUntil (.equal (side J 0) (side J 1)) (side J 6) (pairStep12 J)

def pairRestart : Script (PairRegs J) 12 :=
  ops [.assignment (.copy (side J 7) (side J 0)), .read (side J 7) 11 (side J 2)]

def joinGroup12 : Routine (PairRegs J) 12 :=
  let restart := (pairRestart J).code (side J 6)
  .seq (side J 6) restart (.repeatUntil (.equal (side J 2) (side J 1)) (side J 6)
    (.seq (side J 6) (pairPass12 J) restart))

structure Operand where
  addr : ℕ
  root : ℕ
  handle : Point → ℕ
  hist : Finset Point
  live : Finset Point
  weight : ℕ
  phi : ℕ
  rows : Rows 12

def Operand.stored (d : JoinDelete.Physical.Directory) (a : Operand) :=
  Block12 J d a.root a.handle a.hist a.live a.weight a.phi a.rows

def Operand.atRow (a : Operand) (row : Fin 12 → Word) (next : Word) :=
  row 0 = .ptr a.root ∧ row 5 = .scalar a.weight ∧ row 11 = next

def combine (a b : Operand) (root phi : ℕ) (rows : Rows 12) : Operand :=
  ⟨a.addr, root, (fun p => if p ∈ a.live then a.handle p else b.handle p),
    a.live ∪ b.live, a.live ∪ b.live, a.weight + b.weight, phi, rows⟩

def pairRow' (row : Fin 12 → Word) (root weight : ℕ) (next : Word) :=
  Function.update (Function.update (Function.update row 0 (.ptr root)) 5 (.scalar weight)) 11 next

def pairPrice := 2 * J.regs + 2 * J.C + 40

private theorem pairSafe {u : PairStore J} {a b : Operand} {base frame : Rows 12}
    {d : JoinDelete.Physical.Directory} (ha : a.stored J d) (hb : b.stored J d)
    (eq : u.heap = a.rows ∪ b.rows ∪ (base ∪ frame))
    (dis : (a.rows ∪ b.rows).Disjoint (base ∪ frame)) (bf : base.Disjoint frame)
    (closed : Closed10 (a.rows ∪ b.rows ∪ base).keys (a.rows ∪ b.rows ∪ base))
    (args : ∀ i : Fin J.regs, u.base.base.reg i = .nil ∨
      u.base.base.reg i = .ptr a.root ∨ u.base.base.reg i = .ptr b.root) :
    CallSafe12 (R := J.regs) (u.base (K := 8)) := by
  refine ⟨a.rows ∪ b.rows ∪ base, frame, by change u.heap = _; rw [eq, rows_union_assoc (a.rows ∪ b.rows)],
    rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp dis).2, bf⟩, ?_, closed⟩
  intro i k ptr
  simp only [Finmap.keys_union]
  apply Finset.mem_union_left
  rcases args i with nil | r | r
  · rw [nil] at ptr; contradiction
  · obtain rfl := Word.ptr.inj (r.symm.trans ptr)
    obtain ⟨_, rd, _⟩ := J.root_chain ha
    exact Finset.mem_union_left _ (by simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  · obtain rfl := Word.ptr.inj (r.symm.trans ptr)
    obtain ⟨_, rd, _⟩ := J.root_chain hb
    exact Finset.mem_union_right _ (by simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))

theorem pairStep12_runs (u : PairStore J) {a b : Operand} {base frame : Rows 12}
    {d : JoinDelete.Physical.Directory} (ha : a.stored J d) (hb : b.stored J d)
    (live : Disjoint a.live b.live) (eq : u.heap = a.rows ∪ b.rows ∪ (base ∪ frame))
    (ab : a.rows.Disjoint b.rows) (dis : (a.rows ∪ b.rows).Disjoint (base ∪ frame)) (bf : base.Disjoint frame)
    (closed : Closed10 (a.rows ∪ b.rows ∪ base).keys (a.rows ∪ b.rows ∪ base))
    (dir : DirStored10 d (Barrier.projectN 2 (base ∪ frame)) (a.hist ∪ b.hist))
    {ra rb next} (ar : frame.lookup a.addr = some ra) (br : frame.lookup b.addr = some rb)
    (ca : a.atRow ra (.ptr b.addr)) (cb : b.atRow rb next) (_ne : a.addr ≠ b.addr)
    (cur : u.reg (side J 0) = .ptr a.addr) :
    ∃ t rows root phi work,
      (pairStep12 J).Runs u t work (max (u.size + 1) (J.C * (1 + a.weight + b.weight) + (base ∪ frame).keys.card + 1)) ∧
      work + phi ≤ a.phi + b.phi + J.C * (a.weight + b.weight) + pairPrice J ∧
      (combine a b root phi rows).stored J d ∧ rows.Disjoint (base ∪ frame) ∧
      t.heap = rows ∪ (base ∪ (frame.insert a.addr (pairRow' ra root (a.weight+b.weight) next)).erase b.addr) ∧
      t.reg (side J 0) = next ∧ t.reg (side J 1) = u.reg (side J 1) ∧ t.reg (side J 7) = u.reg (side J 7) := by
  let g := side J
  let x := ClearRegisters.clean u (pairScratch J)
  have clean := ClearRegisters.runs u (pairScratch J) (g 6)
  have kept (i) : x.reg (side J i) = u.reg (side J i) := by
    simp [x, ClearRegisters.clean, pairScratch]
  have blank (i) : x.reg (low J i) = .nil := by
    have m : low J i ∈ pairScratch J := List.mem_map_of_mem (List.mem_finRange i)
    simp [x, ClearRegisters.clean, m]
  have sub (i r) (rd : frame.lookup i = some r) : x.heap.lookup i = some r := by
    have m := Finmap.mem_of_lookup_eq_some rd
    change u.heap.lookup _ = _
    rw [eq, Finmap.lookup_union_right (fun h => dis _ h (Finmap.mem_union.mpr (.inr m))),
      Finmap.lookup_union_right (fun h => bf _ h m), rd]
  obtain ⟨a0, a5, a11⟩ := ca
  obtain ⟨b0, b5, b11⟩ := cb
  let y := ((((((x.put (g 2) (.ptr b.addr)).put (jPort J 0) (.ptr a.root)).put (jPort J 1) (.ptr b.root)).put
    (g 3) next).put (g 4) (.scalar a.weight)).put (g 5) (.scalar b.weight)).put (g 4) (.scalar (a.weight+b.weight : ℕ))
  have ev : (pairRead J).exec x = some y := by
    simp [pairRead, ops, Script.exec, Atom.exec, Assignment.eval, y, Store.put, g, jPort, kept, cur,
      sub _ _ ar, sub _ _ br, a0, a5, a11, b0, b5, b11, Arithmetic.eval]
  have read := ((pairRead J).sound (g 6) ev).1
  have arg0 : y.base.base.reg (port J 0) = .ptr a.root := by
    change y.reg (jPort J 0) = _
    simp [y, g, jPort, Store.put, port, Fin.ext_iff, low, side]
  have arg1 : y.base.base.reg (port J 1) = .ptr b.root := by
    change y.reg (jPort J 1) = _
    simp [y, g, jPort, Store.put]
  have safe : CallSafe12 (R := J.regs) (y.base (K := 8)) := by
    apply pairSafe J (u := y) ha hb eq dis bf closed
    intro i
    by_cases h : i = port J 0
    · exact .inr (.inl (h ▸ arg0))
    by_cases k : i = port J 1
    · exact .inr (.inr (k ▸ arg1))
    left
    change y.reg (low J (Fin.castAdd 1 i)) = _
    simp [y, g, jPort, Store.put, h, k, blank]
  obtain ⟨z, rows, root, phi, work, join, heap, sep, rr, block, cost⟩ :=
    join12_runs J _ safe ha hb live eq ab dis dir arg0 arg1
  have bank := Routine.bank_runs _ (y.extra (K := 8)) join
  rw [PointerMachine.Store.extend_base] at bank
  let w := z.extend (y.extra (K := 8))
  have low9 : w.reg (jPort J 9) = .ptr root := by
    simpa [w, Store.extend, jPort, low, Store.base] using rr
  have hi (i) : w.reg (side J i) = y.reg (side J i) := by simp [w, side, Store.extend, Store.extra]
  have ma := Finmap.mem_of_lookup_eq_some ar
  have mb := Finmap.mem_of_lookup_eq_some br
  have rd : w.heap.lookup a.addr = some ra := by
    change z.heap.lookup _ = _
    rw [heap, Finmap.lookup_union_right (fun h => sep _ h (Finmap.mem_union.mpr (.inr ma))),
      Finmap.lookup_union_right (fun h => bf _ h ma), ar]
  let newRow := pairRow' ra root (a.weight+b.weight) next
  let q : PairStore J := ⟨Function.update w.reg (g 0) next, w.heap.insert a.addr newRow⟩
  have wr : (pairWrite J).exec w = some q := by
    simp [pairWrite, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g, hi, low9, y, jPort,
      kept, cur, rd, Finmap.insert_insert, q, newRow, pairRow']
  have write := (pairWrite J).sound (g 6) wr
  have q2 : q.reg (g 2) = .ptr b.addr := by simp [q, g, hi, y, Store.put, jPort]
  have bmem : b.addr ∈ q.heap := Finmap.mem_insert.mpr (.inr (by
    change b.addr ∈ z.heap
    rw [heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr mb)))))
  have free := Barrier.freeReg_runs q _ q2 bmem
  have run := Routine.seq_runs (g 6) clean (Routine.seq_runs (g 6) read
    (Routine.seq_runs (g 6) bank (Routine.seq_runs (g 6) write.1 free)))
  refine ⟨_, rows, root, phi, _, run.mono le_rfl ?_, ?_, block, sep, ?_, ?_, ?_, ?_⟩
  · have sx : x.size = u.size := rfl
    have sy : (y.base (K := 8)).size = u.size := rfl
    have sw : w.size ≤ _ := bank.output_size
    have sq := write.2
    omega
  · simp only [pairPrice, pairScratch, List.length_map, List.length_finRange, pairRead, pairWrite, ops, Script.cost]
    rw [show 1 + a.weight + b.weight = 1 + (a.weight + b.weight) by omega, Nat.mul_add, Nat.mul_one] at cost
    omega
  · have sf : (rows ∪ base).Disjoint frame :=
      rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sep).2, bf⟩
    have na : a.addr ∉ rows ∪ base := fun h => sf _ h ma
    have nb : b.addr ∉ rows ∪ base := fun h => sf _ h mb
    have s' : (frame.insert a.addr newRow).Disjoint (rows ∪ base) :=
      rows_disjoint_insert_left (rows_disjoint_comm sf) na
    have s'' : ((frame.insert a.addr newRow).erase b.addr).Disjoint (rows ∪ base) :=
      fun i m => s' i (Finmap.mem_erase.mp m).2
    change ((z.heap.insert a.addr newRow).erase b.addr) = _
    rw [heap, ← rows_union_assoc, rows_union_comm sf, rows_insert_union na, rows_erase_union nb,
      rows_union_comm s'', rows_union_assoc]
  · change q.reg (g 0) = _; simp [q]
  · change q.reg (g 1) = _; simp [q, g, hi, y, Store.put, jPort, kept]
  · change q.reg (g 7) = _; simp [q, g, hi, y, Store.put, jPort, kept]
end Pair


section Queue

/-- A group queue lives outside the reachable block heap. Its descriptors
are linked on field 11. Each pass keeps one descriptor per adjacent pair. -/
def queueHead (xs : List Operand) : Word :=
  match xs with
  | [] => .nil
  | x :: _ => .ptr x.addr

def queueMass (xs : List Operand) := (xs.map Operand.weight).sum
def queueBank (xs : List Operand) := (xs.map Operand.phi).sum
def queueLive (xs : List Operand) : Finset Point := xs.foldr (fun x S => x.live ∪ S) ∅
def queueHandles (xs : List Operand) : Finset ℕ :=
  xs.foldr (fun x S => x.live.image x.handle ∪ S) ∅
def queueIds (xs : List Operand) := xs.map Operand.addr

def queueCells (f : Rows 12) : List Operand → Prop
  | [] => True
  | x :: xs => (∃ r, f.lookup x.addr = some r ∧ x.atRow r (queueHead xs)) ∧ queueCells f xs

theorem queueCells.mono {f g xs} (h : queueCells f xs)
    (same : ∀ i ∈ queueIds xs, g.lookup i = f.lookup i) : queueCells g xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨r, rd, link⟩, tail⟩ := h
    exact ⟨⟨r, (same _ (.head _)).trans rd, link⟩, ih tail (fun i m => same i (.tail _ m))⟩

theorem queueCells.mem {f xs} (h : queueCells f xs) {i} (m : i ∈ queueIds xs) : i ∈ f := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    obtain ⟨⟨_, rd, _⟩, tail⟩ := h
    rcases List.mem_cons.mp m with rfl | t
    · exact Finmap.mem_of_lookup_eq_some rd
    · exact ih tail t

variable {d : JoinDelete.Physical.Directory} {U : Finset Point}

/-- Exact partition of a forest's owned block heaps. -/
inductive Blocks12 (J : PhysJoinDelete M) (d : JoinDelete.Physical.Directory) (U : Finset Point) :
    List Operand → Rows 12 → Prop
  | nil : Blocks12 J d U [] ∅
  | cons {x xs a} (block : x.stored J d) (dom : x.hist ⊆ U) (pos : 0 < x.weight)
      (sep : x.rows.Disjoint a) (tail : Blocks12 J d U xs a) :
      Blocks12 J d U (x :: xs) (x.rows ∪ a)

theorem Blocks12.info {xs a} (h : Blocks12 J d U xs a) :
    queueHandles xs ⊆ a.keys ∧ queueLive xs ⊆ U ∧ xs.length ≤ queueMass xs ∧
    a.keys.card ≤ 2 * J.C * queueMass xs := by
  induction h with
  | nil => simp [queueHandles, queueLive, queueMass]
  | @cons x xs a block dom pos sep _ ih =>
    have hm := (J.handle_mem block).1
    rw [Barrier.projectN_keys] at hm
    have size := Block12.space J block
    rw [rows_union_card sep, Finmap.keys_union]
    change _ ∧ _ ∧ xs.length+1 ≤ x.weight + queueMass xs ∧ _ ≤ _ * (x.weight + queueMass xs)
    refine ⟨Finset.union_subset_union (Finset.image_subset_iff.mpr hm) ih.1,
      Finset.union_subset ((J.live_sub_hist block).trans dom) ih.2.1, by omega, ?_⟩
    have bound := Nat.mul_le_mul_left J.C (show 1 + x.weight ≤ 2 * x.weight by omega)
    nlinarith only [bound, size, ih.2.2.2]

private theorem blockClosed {a : Rows 12} {x : Operand}
    (block : x.stored J d) (dom : x.hist ⊆ U)
    (dir : DirStored10 d (Barrier.projectN 2 a) U) :
    Closed10 (x.rows.keys ∪ a.keys) x.rows := by
  intro i r rd k j ptr
  have read : (Barrier.projectN 2 x.rows).lookup i = some (Barrier.projectRow 2 r) := by
    rw [Barrier.projectN_lookup, rd]; rfl
  rcases J.closed_ptrs block i _ read k j ptr with mem | ⟨p, hp, rfl⟩
  · exact Finset.mem_union_left _ (by simpa using mem)
  · obtain ⟨_, atP, _⟩ := dir.1 p (dom hp)
    exact Finset.mem_union_right _ (by simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some atP))

theorem Blocks12.closed {xs a base} (h : Blocks12 J d U xs a)
    (dir : DirStored10 d (Barrier.projectN 2 base) U) : Closed10 (a.keys ∪ base.keys) a := by
  induction h with
  | nil => intro i r rd; simp at rd
  | @cons x xs a block dom _ _ _ ih =>
    intro i r rd k j ptr
    rw [Finmap.keys_union]
    by_cases mem : i ∈ x.rows
    · rw [Finmap.lookup_union_left mem] at rd
      exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
        (blockClosed block dom dir i r rd k j ptr)
    · rw [Finmap.lookup_union_right mem] at rd
      exact Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _) (ih i r rd k j ptr)

theorem combinedHandles {a b : Operand} (dis : Disjoint a.live b.live) (root phi rows) :
    (combine a b root phi rows).live.image (combine a b root phi rows).handle =
      a.live.image a.handle ∪ b.live.image b.handle := by
  simp only [combine, Finset.image_union]
  exact congrArg₂ (· ∪ ·)
    (Finset.image_congr fun p hp => ite_eq_left hp)
    (Finset.image_congr fun p hp => ite_eq_right (Finset.disjoint_right.mp dis hp))

/-- The stationary part may point to queues' stable live handles. It
contains the ticket directory, so every block-owned outgoing edge is safe. -/
structure Queue12 (J : PhysJoinDelete M) (d : JoinDelete.Physical.Directory) (U : Finset Point)
    (base f : Rows 12) (xs : List Operand) (a : Rows 12) : Prop where
  blocks : Blocks12 J d U xs a
  apart : xs.Pairwise (fun x y => Disjoint x.live y.live)
  cells : queueCells f xs
  nd : (queueIds xs).Nodup
  sep : a.Disjoint (base ∪ f)
  bf : base.Disjoint f
  dir : DirStored10 d (Barrier.projectN 2 base) U
  closed : Closed10 (base.keys ∪ queueHandles xs) base

theorem Queue12.closedHeap {base f xs a} (h : Queue12 J d U base f xs a) :
    Closed10 (a ∪ base).keys (a ∪ base) := by
  intro i r rd k j ptr
  rw [Finmap.keys_union]
  by_cases mem : i ∈ a
  · rw [Finmap.lookup_union_left mem] at rd
    exact h.blocks.closed h.dir i r rd k j ptr
  · rw [Finmap.lookup_union_right mem] at rd
    rcases Finset.mem_union.mp (h.closed i r rd k j ptr) with own | hand
    · exact Finset.mem_union_right _ own
    · exact Finset.mem_union_left _ (h.blocks.info.1 hand)

private theorem dirSub {a g : Rows 12} {V : Finset Point} (h : DirStored10 d (Barrier.projectN 2 a) U)
    (dom : V ⊆ U) (sub : ∀ i r, a.lookup i = some r → g.lookup i = some r) :
    DirStored10 d (Barrier.projectN 2 g) V := by
  refine ⟨fun p m => ?_, fun p hp q hq => h.2 (dom hp) (dom hq)⟩
  obtain ⟨r, rd, hx, hy⟩ := h.1 p (dom m)
  rw [Barrier.projectN_lookup] at rd
  obtain ⟨row, read, rfl⟩ := Option.map_eq_some_iff.mp rd
  exact ⟨_, by rw [Barrier.projectN_lookup, sub _ _ read]; rfl, hx, hy⟩

private theorem queueApart_cons {x : Operand} {xs : List Operand} :
    (x :: xs).Pairwise (fun a b => Disjoint a.live b.live) ↔
      Disjoint x.live (queueLive xs) ∧ xs.Pairwise (fun a b => Disjoint a.live b.live) := by
  rw [List.pairwise_cons]
  refine and_congr ?_ Iff.rfl
  induction xs with
  | nil => simp [queueLive]
  | cons y ys ih =>
    simp only [queueLive, List.foldr_cons, Finset.disjoint_union_right, List.forall_mem_cons]
    exact and_congr_right fun _ => ih


def queueHandleAt : List Operand → Point → Option ℕ
  | [], _ => none
  | x :: xs, p => if p ∈ x.live then some (x.handle p) else queueHandleAt xs p

structure QueueChange (f : Rows 12) (xs : List Operand) (g : Rows 12) (ys : List Operand) : Prop where
  head : queueHead ys = queueHead xs
  mass : queueMass ys = queueMass xs
  live : queueLive ys = queueLive xs
  hands : queueHandles ys = queueHandles xs
  binding : queueHandleAt ys = queueHandleAt xs
  sub : queueIds ys ⊆ queueIds xs
  same : ∀ i ∉ queueIds xs, g.lookup i = f.lookup i
  count : g.keys.card + xs.length = f.keys.card + ys.length

theorem QueueChange.refl (f xs) : QueueChange f xs f xs :=
  ⟨rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, fun _ _ => rfl, rfl⟩

theorem QueueChange.trans {f g h xs ys zs} (a : QueueChange f xs g ys) (b : QueueChange g ys h zs) :
    QueueChange f xs h zs := by
  refine ⟨b.head.trans a.head, b.mass.trans a.mass, b.live.trans a.live, b.hands.trans a.hands, b.binding.trans a.binding,
    (fun _ m => a.sub (b.sub m)), fun i m => (b.same i (fun k => m (a.sub k))).trans (a.same i m), ?_⟩
  have := a.count
  have := b.count
  omega

def passRate (J : PhysJoinDelete M) := J.C + pairPrice J + 4
def groupPeak (J : PhysJoinDelete M) (xs : List Operand) (base f : Rows 12) :=
  2 * J.C * queueMass xs + base.keys.card + f.keys.card + J.C + 1

private theorem Queue12.size {base f xs a} (h : Queue12 J d U base f xs a) :
    (a ∪ (base ∪ f)).keys.card + 1 ≤ groupPeak J xs base f := by
  rw [rows_union_card h.sep, rows_union_card h.bf, groupPeak]
  have := h.blocks.info.2.2.2
  omega

private theorem queueSwap {a b : Rows 12} (ab : a.Disjoint b) (f : Rows 12) :
    a ∪ (b ∪ f) = b ∪ (a ∪ f) := by rw [← rows_union_assoc, rows_union_comm ab, rows_union_assoc]

private theorem Queue12.pushBase {x : Operand} {base f xs a}
    (q : Queue12 J d U base f (x :: xs) (x.rows ∪ a))
    (tail : Blocks12 J d U xs a) (block : x.stored J d) (dom : x.hist ⊆ U)
    (xa : x.rows.Disjoint a) :
    Queue12 J d U (x.rows ∪ base) f xs a := by
  obtain ⟨xb, ab⟩ := rows_disjoint_union_left.mp q.sep
  obtain ⟨xbase, xf⟩ := rows_disjoint_union_right.mp xb
  refine ⟨tail, (List.pairwise_cons.mp q.apart).2, q.cells.2, (List.nodup_cons.mp q.nd).2,
    by rw [rows_union_assoc]; exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm xa, ab⟩,
    rows_disjoint_union_left.mpr ⟨xf, q.bf⟩, dirSub q.dir (Finset.Subset.refl _) ?_, ?_⟩
  · intro i r rd
    rw [Finmap.lookup_union_right (fun m => xbase i m (Finmap.mem_of_lookup_eq_some rd)), rd]
  · intro i r rd k j ptr
    rw [Finmap.keys_union]
    by_cases mi : i ∈ x.rows
    · rw [Finmap.lookup_union_left mi] at rd
      exact Finset.mem_union_left _ (blockClosed block dom q.dir i r rd k j ptr)
    · rw [Finmap.lookup_union_right mi] at rd
      rcases Finset.mem_union.mp (q.closed i r rd k j ptr) with m | m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ m)
      rcases Finset.mem_union.mp m with hand | rest
      · have hm := (J.handle_mem block).1
        rw [Barrier.projectN_keys] at hm
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.image_subset_iff.mpr hm hand))
      · exact Finset.mem_union_right _ rest

private theorem Queue12.restore {x : Operand} {base f xs a g ys c}
    (q : Queue12 J d U base f (x :: xs) (x.rows ∪ a))
    (tail : Queue12 J d U (x.rows ∪ base) g ys c) (change : QueueChange f xs g ys)
    (block : x.stored J d) (dom : x.hist ⊆ U) (pos : 0 < x.weight) :
    Queue12 J d U base g (x :: ys) (x.rows ∪ c) := by
  have dis := tail.sep
  rw [rows_union_assoc] at dis
  obtain ⟨cx, cb⟩ := rows_disjoint_union_right.mp dis
  have n := (List.nodup_cons.mp q.nd).1
  obtain ⟨r, read, atRow⟩ := q.cells.1
  refine ⟨.cons block dom pos (rows_disjoint_comm cx) tail.blocks, queueApart_cons.mpr
    ⟨change.live.symm ▸ (queueApart_cons.mp q.apart).1, tail.apart⟩,
    ⟨⟨r, (change.same _ n).trans read, by rw [change.head]; exact atRow⟩, tail.cells⟩,
    List.nodup_cons.mpr ⟨fun m => n (change.sub m), tail.nd⟩, ?_,
    (rows_disjoint_union_left.mp tail.bf).2, q.dir, ?_⟩
  · have xb := (rows_disjoint_union_right.mp (rows_disjoint_union_left.mp q.sep).1).1
    exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_right.mpr
      ⟨xb, (rows_disjoint_union_left.mp tail.bf).1⟩, cb⟩
  · change Closed10 (base.keys ∪ (x.live.image x.handle ∪ queueHandles ys)) base
    rw [change.hands]; exact q.closed

private theorem Queue12.reduce {x y : Operand} {base f xs a rows root phi ra rb}
    (q : Queue12 J d U base f (x :: y :: xs) (x.rows ∪ (y.rows ∪ a)))
    (tail : Blocks12 J d U xs a) (pos : 0 < x.weight)
    (read : f.lookup x.addr = some ra) (read' : f.lookup y.addr = some rb)
    (block : (combine x y root phi rows).stored J d)
    (sep : rows.Disjoint (a ∪ (base ∪ f))) :
    let z := combine x y root phi rows
    let g := (f.insert x.addr (pairRow' ra root (x.weight+y.weight) (queueHead xs))).erase y.addr
    Queue12 J d U base g (z :: xs) (rows ∪ a) ∧ QueueChange f (x :: y :: xs) g (z :: xs) := by
  intro z g
  have xLive := queueApart_cons.mp q.apart
  have yLive := queueApart_cons.mp xLive.2
  obtain ⟨xy, xr⟩ := Finset.disjoint_union_right.mp xLive.1
  have nn : (x.addr :: y.addr :: queueIds xs).Nodup := q.nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  obtain ⟨⟨ne, nx⟩, ny, nd⟩ := nn
  have gsub : ∀ i ∈ g, i ∈ f := by
    intro i mi
    rcases Finmap.mem_insert.mp (Finmap.mem_erase.mp mi).2 with e | m
    · exact e.symm ▸ Finmap.mem_of_lookup_eq_some read
    · exact m
  have same (i) (ix : i ≠ x.addr) (iy : i ≠ y.addr) : g.lookup i = f.lookup i := by
    rw [show g = _ from rfl, Finmap.lookup_erase_ne iy, Finmap.lookup_insert_of_ne _ ix]
  have hands : queueHandles (z :: xs) = queueHandles (x :: y :: xs) := by
    change z.live.image z.handle ∪ queueHandles xs = x.live.image x.handle ∪ (y.live.image y.handle ∪ queueHandles xs)
    rw [← Finset.union_assoc, combinedHandles xy]
  have bound : z.hist ⊆ U := by
    have sub := q.blocks.info.2.1
    exact Finset.union_subset (fun _ m => sub (Finset.mem_union_left _ m))
      (fun _ m => sub (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
  have sz : g.keys.card + 1 = f.keys.card := by
    let r := pairRow' ra root (x.weight+y.weight) (queueHead xs)
    have k : (f.insert x.addr r).keys = f.keys := by
      ext i; simp only [Finmap.mem_keys, Finmap.mem_insert]
      exact or_iff_right_of_imp fun e => e.symm ▸ Finmap.mem_of_lookup_eq_some read
    change ((f.insert x.addr r).erase y.addr).keys.card + 1 = _
    rw [Finmap.keys_erase, k, Finset.card_erase_add_one (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read'))]
  have fr {h : Rows 12} (dis : h.Disjoint f) : h.Disjoint g := fun i m n => dis i m (gsub i n)
  have af := (rows_disjoint_union_left.mp (rows_disjoint_union_left.mp q.sep).2).2
  obtain ⟨ra', rf⟩ := rows_disjoint_union_right.mp sep
  have lift {h : Rows 12} (dis : h.Disjoint (base ∪ f)) : h.Disjoint (base ∪ g) := by
    rw [rows_disjoint_union_right] at dis ⊢; exact ⟨dis.1, fr dis.2⟩
  refine ⟨⟨.cons block bound (Nat.add_pos_left pos _) ra' tail, queueApart_cons.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨xr, yLive.1⟩, yLive.2⟩, ?_, List.nodup_cons.mpr ⟨nx, nd⟩,
      rows_disjoint_union_left.mpr ⟨lift rf, lift af⟩, fr q.bf, q.dir, by rw [hands]; exact q.closed⟩,
    ⟨rfl, ?_, ?_, hands, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨⟨pairRow' ra root (x.weight+y.weight) (queueHead xs), ?_, ?_⟩,
      q.cells.2.2.mono (fun i mi => same i (fun e => nx (e ▸ mi)) (fun e => ny (e ▸ mi)))⟩
    · exact (Finmap.lookup_erase_ne ne).trans (Finmap.lookup_insert _)
    · simp [Operand.atRow, z, combine, pairRow']
  · simp [queueMass, z, combine, Nat.add_assoc]
  · simp [queueLive, z, combine, Finset.union_assoc]
  · funext p
    by_cases m : p ∈ x.live <;> simp [queueHandleAt, z, combine, m]
  · exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  · intro i m
    exact same i (fun e => m (e.symm ▸ List.mem_cons_self)) (fun e => m (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  · simp only [List.length_cons]; omega


private theorem QueueChange.cons {x : Operand} {f xs g ys} (change : QueueChange f xs g ys)
    (_n : x.addr ∉ queueIds xs) : QueueChange f (x :: xs) g (x :: ys) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, List.cons_subset_cons _ change.sub, ?_, ?_⟩
  · exact congrArg (x.weight + ·) change.mass
  · exact congrArg (x.live ∪ ·) change.live
  · exact congrArg (x.live.image x.handle ∪ ·) change.hands
  · funext p; simp only [queueHandleAt, change.binding]
  · intro i m; exact change.same i (fun k => m (.tail _ k))
  · have := change.count; simp only [List.length_cons]; omega

theorem pairPass12_runs {xs a base f} (q : Queue12 J d U base f xs a) (u : PairStore J)
    (eq : u.heap = a ∪ (base ∪ f)) (cur : u.reg (side J 0) = queueHead xs)
    (zero : u.reg (side J 1) = .nil) (n : ℕ) (len : xs.length = 2 * n) :
    ∃ t ys g c work, (pairPass12 J).Runs u t work (groupPeak J xs base f) ∧
      work + queueBank ys ≤ queueBank xs + passRate J * queueMass xs + 1 ∧
      t.heap = c ∪ (base ∪ g) ∧ Queue12 J d U base g ys c ∧ QueueChange f xs g ys ∧
      ys.length = n ∧ t.reg (side J 0) = .nil ∧ t.reg (side J 1) = .nil ∧
      t.reg (side J 7) = u.reg (side J 7) := by
  induction n generalizing xs a base f u with
  | zero =>
    have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have done_ : (Comparison.equal (side J 0) (side J 1)).target u = some true := by
      simp [Comparison.target, cur, queueHead, zero]
    have size : u.size + 1 ≤ groupPeak J [] base f := by unfold Store.size; rw [eq]; exact q.size
    exact ⟨u, [], f, a, _, (Routine.until_done (reg := side J 6) (body := pairStep12 J) done_).mono le_rfl
      (by omega), by simp [queueBank, queueMass], eq, q, .refl _ _, rfl, cur, zero, rfl⟩
  | succ n ih =>
    match xs with
    | [] => simp at len
    | [_] => simp only [List.length_cons, List.length_nil] at len; omega
    | x :: y :: xs =>
      simp only [List.length_cons] at len
      have go : (Comparison.equal (side J 0) (side J 1)).target u = some false := by
        simp [Comparison.target, cur, queueHead, zero]
      cases q.blocks with
      | cons hx dx px sx tail =>
        cases tail with
        | @cons _ _ rest hy dy py sy tail =>
          obtain ⟨⟨rx, read, atx⟩, ⟨ry, read', aty⟩, _⟩ := q.cells
          have xy := (List.pairwise_cons.mp q.apart).1 y (.head _)
          have ne : x.addr ≠ y.addr := fun e => (List.nodup_cons.mp q.nd).1 (e.symm ▸ List.mem_cons_self)
          obtain ⟨xyD, xr⟩ := rows_disjoint_union_right.mp sx
          have qr := q.sep
          rw [← rows_union_assoc] at qr
          obtain ⟨both, rf⟩ := rows_disjoint_union_left.mp qr
          have rbf : (rest ∪ base).Disjoint f :=
            rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp rf).2, q.bf⟩
          have split : u.heap = x.rows ∪ y.rows ∪ (rest ∪ base ∪ f) := by rw [eq]; simp only [rows_union_assoc]
          have sep : (x.rows ∪ y.rows).Disjoint (rest ∪ base ∪ f) := by
            rw [rows_union_assoc, rows_disjoint_union_right]
            exact ⟨rows_disjoint_union_left.mpr ⟨xr, sy⟩, both⟩
          have closed : Closed10 (x.rows ∪ y.rows ∪ (rest ∪ base)).keys (x.rows ∪ y.rows ∪ (rest ∪ base)) := by
            simpa only [rows_union_assoc] using q.closedHeap
          have dir : DirStored10 d (Barrier.projectN 2 (rest ∪ base ∪ f)) (x.hist ∪ y.hist) :=
            dirSub q.dir (Finset.union_subset dx dy) fun i r rd => by
              have m := Finmap.mem_of_lookup_eq_some rd
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr m)),
                Finmap.lookup_union_right (fun h => rf i h (Finmap.mem_union.mpr (.inl m))), rd]
          obtain ⟨v, rows, root, phi, k, run, pay, block, dis, heap, next, z, keep⟩ :=
            pairStep12_runs J u hx hy xy split xyD sep rbf closed dir read read' atx aty ne cur
          rw [rows_union_assoc] at dis
          let b := combine x y root phi rows
          let g := (f.insert x.addr (pairRow' rx root (x.weight+y.weight) (queueHead xs))).erase y.addr
          have out : v.heap = rows ∪ (rest ∪ (base ∪ g)) := by rw [heap, rows_union_assoc rest]
          obtain ⟨q', ch⟩ := q.reduce tail px read read' block dis
          have pos : 0 < b.weight := Nat.add_pos_left px _
          have dom : b.hist ⊆ U := Finset.union_subset ((J.live_sub_hist hx).trans dx) ((J.live_sub_hist hy).trans dy)
          have dr := (rows_disjoint_union_right.mp dis).1
          have recQ := q'.pushBase tail block dom dr
          have recEq : v.heap = rest ∪ (rows ∪ base ∪ g) := by rw [out, queueSwap dr, rows_union_assoc rows]
          obtain ⟨t, ys, g', c, k', loop, price, result, tail', ch', length, nil, zero', held⟩ :=
            ih recQ v recEq next (z.trans zero) (by omega)
          have whole := q'.restore tail' ch' block dom pos
          have newChange := ch.trans (ch'.cons (x := b) (List.nodup_cons.mp q'.nd).1)
          have out' : t.heap = rows ∪ c ∪ (base ∪ g') := by
            have sep' := tail'.sep
            rw [rows_union_assoc] at sep' result
            rw [result, queueSwap (rows_disjoint_union_right.mp sep').1, rows_union_assoc rows]; rfl
          refine ⟨t, b :: ys, g', rows ∪ c, _, (Routine.until_step go run loop).mono le_rfl ?_,
            ?_, out', whole, newChange, by simp [length], nil, zero', held.trans keep⟩
          · have su : u.size + 1 ≤ groupPeak J (x :: y :: xs) base f := by
              unfold Store.size; rw [eq]; exact q.size
            have sv := run.output_size
            have restSize := tail.info.2.2.2
            have rowSize : rows.keys.card ≤ 2*J.C*(x.weight+y.weight) := by
              have s := Block12.space J block
              change rows.keys.card ≤ J.C * (1 + (x.weight + y.weight)) at s
              have bnd := Nat.mul_le_mul_left J.C (show 1+(x.weight+y.weight) ≤ 2*(x.weight+y.weight) by omega)
              nlinarith only [s, bnd]
            have gsize : g.keys.card + 1 = f.keys.card := by
              have chCount : g.keys.card + (x :: y :: xs).length = f.keys.card + (b :: xs).length := ch.count
              simp only [List.length_cons] at chCount; omega
            have db := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp dis).2).1
            have drb := (rows_disjoint_union_right.mp rf).1
            have sz : (rest ∪ base ∪ f).keys.card = rest.keys.card + base.keys.card + f.keys.card := by
              rw [rows_union_card rbf, rows_union_card drb]
            have mult : J.C * (1 + x.weight + y.weight) ≤ J.C + 2*J.C*(x.weight+y.weight) := by
              nlinarith
            have small : groupPeak J xs (rows ∪ base) g ≤ groupPeak J (x :: y :: xs) base f := by
              rw [groupPeak, rows_union_card db, groupPeak,
                show queueMass (x :: y :: xs) = (x.weight+y.weight) + queueMass xs by simp [queueMass, Nat.add_assoc],
                Nat.mul_add (2*J.C)]
              omega
            have bound : J.C * (1 + x.weight + y.weight) + (rest ∪ base ∪ f).keys.card + 1 ≤
                groupPeak J (x :: y :: xs) base f := by
              rw [groupPeak, show queueMass (x :: y :: xs) = (x.weight+y.weight) + queueMass xs by
                simp [queueMass, Nat.add_assoc], Nat.mul_add (2*J.C)]
              omega
            exact max_le (max_le (by omega) (max_le su bound)) (max_le (sv.trans (max_le su bound)) small)
          · change k + 2 + k' + (phi + queueBank ys) ≤
              x.phi + (y.phi + queueBank xs) + passRate J * (x.weight + (y.weight + queueMass xs)) + 1
            have paid := Nat.mul_le_mul_left (pairPrice J + 4) (show 1 ≤ x.weight+y.weight by omega)
            unfold passRate at price ⊢
            nlinarith only [pay, price, paid]


private theorem pairRestart_runs {xs a base f} (q : Queue12 J d U base f xs a)
    (u : PairStore J) (eq : u.heap = a ∪ (base ∪ f)) (nonempty : xs ≠ [])
    (cur : u.reg (side J 7) = queueHead xs) (zero : u.reg (side J 1) = .nil) :
    ∃ t, ((pairRestart J).code (side J 6)).Runs u t 4 u.size ∧ t.heap = u.heap ∧
      t.reg (side J 0) = queueHead xs ∧ t.reg (side J 1) = .nil ∧
      t.reg (side J 2) = queueHead xs.tail ∧ t.reg (side J 7) = queueHead xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨r, rd, _, _, link⟩ := q.cells.1
    have m := Finmap.mem_of_lookup_eq_some rd
    have read : u.heap.lookup x.addr = some r := by
      rw [eq, Finmap.lookup_union_right (fun h => q.sep _ h (Finmap.mem_union.mpr (.inr m))),
        Finmap.lookup_union_right (fun h => q.bf _ h m), rd]
    let t := (u.put (side J 0) (.ptr x.addr)).put (side J 2) (queueHead xs)
    have ev : (pairRestart J).exec u = some t := by
      simp [pairRestart, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, cur, queueHead, read, link, t]
    exact ⟨t, ((pairRestart J).sound (side J 6) ev).1, rfl, by simp [t, Store.put, queueHead],
      by simp [t, Store.put, zero], by simp [t, Store.put], by simp [t, Store.put, cur]⟩

def groupLoop (J : PhysJoinDelete M) : Routine (PairRegs J) 12 :=
  .repeatUntil (.equal (side J 2) (side J 1)) (side J 6)
    (.seq (side J 6) (pairPass12 J) ((pairRestart J).code (side J 6)))

private theorem groupLoop_runs {xs a base f} (q : Queue12 J d U base f xs a)
    (u : PairStore J) (eq : u.heap = a ∪ (base ∪ f)) (k : ℕ) (len : xs.length = 2^k)
    (cur : u.reg (side J 0) = queueHead xs) (zero : u.reg (side J 1) = .nil)
    (second : u.reg (side J 2) = queueHead xs.tail) (head : u.reg (side J 7) = queueHead xs) :
    ∃ t z g c work, (groupLoop J).Runs u t work (groupPeak J xs base f) ∧
      work + z.phi ≤ queueBank xs + k * (passRate J * queueMass xs + 8) + 1 ∧
      t.heap = c ∪ (base ∪ g) ∧ Queue12 J d U base g [z] c ∧ QueueChange f xs g [z] ∧
      t.reg (side J 7) = .ptr z.addr := by
  induction k generalizing xs u a f with
  | zero =>
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
    have done_ : (Comparison.equal (side J 2) (side J 1)).target u = some true := by
      simp [Comparison.target, second, zero, queueHead]
    have su : u.size + 1 ≤ groupPeak J [z] base f := by unfold Store.size; rw [eq]; exact q.size
    refine ⟨u, z, f, a, 1, ?_, by simp [queueBank, Nat.add_comm], eq, q, .refl _ _, head⟩
    exact (Routine.until_done done_).mono le_rfl (by omega)
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm] at len
    have pos : 0 < 2^k := by positivity
    have go : (Comparison.equal (side J 2) (side J 1)).target u = some false := by
      have ne : xs.tail ≠ [] := by
        intro e; have := List.length_tail (l := xs); rw [e, List.length_nil] at this; omega
      rw [Comparison.target, second, zero]
      cases h : xs.tail with
      | nil => contradiction
      | cons => simp [queueHead]
    obtain ⟨v, ys, g, b, work, pass, pay, heap, q', ch, length, _, z, h⟩ :=
      pairPass12_runs q u eq cur zero (2^k) len
    obtain ⟨w, reset, wh, w0, w1, w2, w7⟩ :=
      pairRestart_runs q' v heap (List.ne_nil_of_length_pos (by omega)) (h.trans (head.trans ch.head.symm)) z
    obtain ⟨t, final, g', c, cost, loop, price, out, q'', change, kept⟩ :=
      ih q' w (wh.trans heap) length w0 w1 w2 w7
    have step := Routine.until_step go (Routine.seq_runs (side J 6) pass reset) loop
    refine ⟨t, final, g', c, _, step.mono le_rfl ?_, ?_, out, q'', ch.trans change, kept⟩
    · have small : groupPeak J ys base g ≤ groupPeak J xs base f := by
        rw [groupPeak, ch.mass, groupPeak]
        have := ch.count; omega
      have su : u.size + 1 ≤ groupPeak J xs base f := by unfold Store.size; rw [eq]; exact q.size
      have := pass.output_size
      have := reset.output_size
      omega
    · rw [ch.mass] at price
      rw [Nat.succ_mul]; omega

/-- Reduce a full rank to one block, consuming both input heaps at each
join and releasing exactly one descriptor for each reduction. -/
theorem joinGroup12_runs {xs a base f} (q : Queue12 J d U base f xs a)
    (u : PairStore J) (eq : u.heap = a ∪ (base ∪ f)) (k : ℕ) (len : xs.length = 2^k)
    (zero : u.reg (side J 1) = .nil) (head : u.reg (side J 7) = queueHead xs) :
    ∃ t z g work, (joinGroup12 J).Runs u t work (groupPeak J xs base f) ∧
      work + z.phi ≤ queueBank xs + k * (passRate J * queueMass xs + 8) + 6 ∧
      t.heap = z.rows ∪ (base ∪ g) ∧ z.rows.Disjoint (base ∪ g) ∧ base.Disjoint g ∧
      z.stored J d ∧ z.hist ⊆ U ∧ z.live = queueLive xs ∧ z.weight = queueMass xs ∧
      z.live.image z.handle = queueHandles xs ∧ queueCells g [z] ∧ QueueChange f xs g [z] ∧
      g.keys.card + xs.length = f.keys.card + 1 ∧ t.reg (side J 7) = .ptr z.addr := by
  have pos : 0 < 2^k := by positivity
  obtain ⟨v, restart, heap, v0, v1, v2, v7⟩ :=
    pairRestart_runs q u eq (List.ne_nil_of_length_pos (by omega)) head zero
  obtain ⟨t, z, g, c, cost, loop, pay, out, q', ch, keep⟩ :=
    groupLoop_runs q v (heap.trans eq) k len v0 v1 v2 v7
  have blocks := q'.blocks
  cases blocks with
  | cons hz dm _ _ tail =>
    cases tail
    have sep := q'.sep
    rw [Finmap.union_empty] at out sep
    have su : u.size + 1 ≤ groupPeak J xs base f := by unfold Store.size; rw [eq]; exact q.size
    exact ⟨t, z, g, _, (Routine.seq_runs (side J 6) restart loop).mono le_rfl (by omega), by omega, out,
      sep, q'.bf, hz, dm, by simpa [queueLive] using ch.live, by simpa [queueMass] using ch.mass,
      by simpa [queueHandles] using ch.hands, q'.cells, ch, ch.count, keep⟩
end Queue

end Journal
end SlotOperations
end DCH.Unified.Bootstrap.PrimaryCatalog
