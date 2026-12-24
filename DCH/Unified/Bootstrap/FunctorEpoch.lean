module

public import DCH.Unified.Bootstrap.PolyNavRun
public import DCH.Unified.Bootstrap.PrimaryTicket
public import DCH.Parametric.RecordRebase
import Mathlib.Tactic

/-! Physical bootstrap accounting. A second tagged phase in the proof tracks
the measured shadow calls. Its balance, the primary potential, and the fleet
credit are independent accounts. Only the growth deposit crosses epochs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.FunctorEpoch
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Outer.Catalog
open Sentinels.Symbolic CostShadow PolyFleet PolyNav PolyNavSplit PrimaryTicket
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {b : TicketBook} {j : ℕ}

/-- The exact shadow run appearing in the postcondition of polyNavRun. -/
def shadowRun (D : ℕ → ℕ) (b : TicketBook) (j : ℕ) (idx : Sentinels.Symbolic.Mutable V)
    (cs : List SCall) :=
  RecordKeys.run (costHeap D) b.decode j (costState (RecordKeys.Mutable.named b.tag idx))
    (cs.map (RecordKeys.Call.named b.tag))

/-- The compact whole-trace estimate also holds for the physical record program. -/
theorem shadow_trace_bound {s : Dynamic.Local hs hp b.decode b.tag j}
    {idx ps d sc cs w elapsed prim} (tr : SymbolicTrace s idx ps d sc cs w elapsed prim)
    (big : 256 ≤ j) (mon : Monotone D) :
    (shadowRun D b j (Sentinels.Symbolic.empty hp) sc).time ≤
      2 * symbolicFee hs (costHeap D) *
        ((ps.length + 4 * j ^ 3) * j + d * (D (j ^ 4)) ^ 2 + 400 * d * (j + 1)) := by
  have seed : costState (RecordKeys.Mutable.named b.tag (Sentinels.Symbolic.empty hp)) =
      RecordKeys.Mutable.named b.tag (Sentinels.Symbolic.empty (costHeap D)) := by
    simp only [costState, RecordKeys.Mutable.named, Sentinels.Symbolic.empty, shadowDB,
      BucketMemory.empty, shadowStore_empty]
  rw [shadowRun, seed, RecordKeys.run_named]
  exact costHeap_exec_bound tr big mon

/-- The primary and its owner table are identical. The directory and the
shadow database are compared in exactly the view used by the machine. -/
structure Mirror (s : TaggedPhase hs hp b j) (t : TaggedPhase hs (costHeap D) b j) : Prop where
  frame : t.frame = s.frame
  owners : t.owners = s.owners
  index : RecordKeys.Mutable.named b.tag t.idx = costState (RecordKeys.Mutable.named b.tag s.idx)

variable {s : TaggedPhase hs hp b j} {t : TaggedPhase hs (costHeap D) b j}

theorem mirror_empty (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V D) (b : TicketBook) (j : ℕ) :
    Mirror (TaggedPhase.empty hs hp b j) (TaggedPhase.empty hs (costHeap D) b j) := by
  refine ⟨rfl, rfl, ?_⟩
  change RecordKeys.Mutable.named b.tag (Sentinels.Symbolic.empty (costHeap D)) =
    costState (RecordKeys.Mutable.named b.tag (Sentinels.Symbolic.empty hp))
  simp only [costState, RecordKeys.Mutable.named, Sentinels.Symbolic.empty, shadowDB,
    BucketMemory.empty, shadowStore_empty]

theorem Mirror.rebase (m : Mirror s t) {b' : TicketBook} (ext : b.Extends b') :
    Mirror (s.rebase ext) (t.rebase ext) := by
  refine ⟨m.frame, m.owners, ?_⟩
  change RecordKeys.Mutable.named b'.tag t.idx = costState (RecordKeys.Mutable.named b'.tag s.idx)
  have eq : ∀ p ∈ b.domain, b.tag p = b'.tag p := fun p h => (ext.tag p h).symm
  rw [← RecordKeys.Mutable.support_eq (RecordCatalog.scope t).2 eq,
    ← RecordKeys.Mutable.support_eq (RecordCatalog.scope s).2 eq, m.index]

theorem Mirror.run (m : Mirror s t) (cs : List SCall) :
    shadowRun D b j s.idx cs = RecordKeys.liftRun (RecordKeys.Mutable.named b.tag)
      (ExecSymbolic (costHeap D) b.decode b.tag j t.idx cs) := by
  rw [shadowRun, ← m.index, RecordKeys.run_named]

def addCalls (s : TaggedPhase hs hp b j) (p : Point) (big room fresh) :=
  (s.frame.add p big room fresh).data.symbolic b.tag

def eraseCalls (s : TaggedPhase hs hp b j) (p : Point) (big hit) :=
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p hit)
  (s.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).data.symbolic b.tag

theorem Mirror.install (m : Mirror s t) (p : Point) (big room fresh permit)
    (post : (shadowRun D b j s.idx (addCalls s p big room fresh)).ret.data =
      costState (RecordKeys.Mutable.named b.tag (s.install p big room fresh permit).ret.idx)) :
    let z := t.install p big (by unfold TaggedPhase.count; rw [m.frame]; exact room)
      (by unfold TaggedPhase.live; rw [m.frame]; exact fresh) permit
    Mirror (s.install p big room fresh permit).ret z.ret ∧
      (shadowRun D b j s.idx (addCalls s p big room fresh)).time ≤ z.time := by
  rw [m.run] at post ⊢
  obtain ⟨f, u, o, d, w, _⟩ := s
  obtain ⟨f', v, o', d', w', _⟩ := t
  obtain ⟨ef, eo, _⟩ := m
  dsimp only at ef eo
  subst f' o'
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · simp only [TaggedPhase.install, Added.execute, Added.emit_ok, addCalls,
      RecordKeys.liftRun] at post ⊢
    exact post
  · simp only [TaggedPhase.install, Added.execute, Added.emit_ok, addCalls, RecordKeys.liftRun]
    omega

theorem Mirror.remove (m : Mirror s t) (p : Point) (big hit)
    (post : (shadowRun D b j s.idx (eraseCalls s p big hit)).ret.data =
      costState (RecordKeys.Mutable.named b.tag (s.remove p big hit).ret.idx)) :
    let z := t.remove p big (by unfold TaggedPhase.live; rw [m.frame]; exact hit)
    Mirror (s.remove p big hit).ret z.ret ∧
      (shadowRun D b j s.idx (eraseCalls s p big hit)).time ≤ z.time := by
  rw [m.run] at post ⊢
  obtain ⟨f, u, o, d, w, _⟩ := s
  obtain ⟨f', v, o', d', w', _⟩ := t
  obtain ⟨ef, eo, _⟩ := m
  dsimp only at ef eo
  subst f' o'
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · simp only [TaggedPhase.remove, Removed.execute, Removed.emit_ok, eraseCalls,
      RecordKeys.liftRun] at post ⊢
    exact post
  · simp only [TaggedPhase.remove, Removed.execute, Removed.emit_ok, eraseCalls, RecordKeys.liftRun]
    exact le_trans (le_trans (le_trans (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
      (Nat.le_add_left ..)) (Nat.le_add_left ..)) (Nat.le_add_right ..)

/-- Convert the postcondition of the record machine to the model used
by the tagged kernel. No equality of the two clocks is required. -/
def recordRun (hp : VerticalHeap V D) (b : TicketBook) (j : ℕ)
    (idx : Sentinels.Symbolic.Mutable V) (cs : List SCall) :=
  RecordKeys.run hp b.decode j (RecordKeys.Mutable.named b.tag idx)
    (cs.map (RecordKeys.Call.named b.tag))

theorem add_result (u : Tagged hs hp j) (p : Point) (big room fresh) :
    (recordRun hp (u.book.intern p).ret j u.data.idx
      (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)).ret.data =
      RecordKeys.Mutable.named (u.book.intern p).ret.tag (u.add p big room fresh).ret.data.idx := by
  rw [recordRun, RecordKeys.run_named]
  simp only [Tagged.add, TaggedPhase.install, Added.execute, Added.emit_ok, addCalls,
    RecordKeys.liftRun, TaggedPhase.rebase, ExecSymbolic]

theorem erase_result (u : Tagged hs hp j) (p : Point) (big hit) :
    (recordRun hp u.book j u.data.idx (eraseCalls u.data p big hit)).ret.data =
      RecordKeys.Mutable.named u.book.tag (u.erase p big hit).ret.data.idx := by
  rw [recordRun, RecordKeys.run_named]
  simp only [Tagged.erase, TaggedPhase.remove, Removed.execute, Removed.emit_ok, eraseCalls,
    RecordKeys.liftRun, ExecSymbolic]

/-- A new ticket changes neither the old shadow credit nor the resident rows. -/
theorem add_bound (u : Tagged hs hp j) {v : TaggedPhase hs (costHeap D) u.book j}
    (m : Mirror u.data v) (p : Point) (big room fresh) (mon : Monotone D)
    (post : (shadowRun D (u.book.intern p).ret j u.data.idx
        (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)).ret.data =
      costState (RecordKeys.Mutable.named (u.book.intern p).ret.tag
        (u.add p big room fresh).ret.data.idx)) :
    let z := u.add p big room fresh
    let zC := shadowRun D (u.book.intern p).ret j u.data.idx
      (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)
    ∃ v', Mirror z.ret.data v' ∧
      zC.time + v'.balance ≤ v.balance + Tagged.factor hs (costHeap D) * (j + 1) ∧
      z.time + z.ret.data.balance ≤ u.data.balance + Tagged.factor hs hp * (j + 1) := by
  have cnt : v.count = u.data.count := by unfold TaggedPhase.count; rw [m.frame]
  have live : v.live = u.data.live := by unfold TaggedPhase.live; rw [m.frame]
  let other : Tagged hs (costHeap D) j := ⟨u.book, v, u.allocated.trans_eq cnt.symm⟩
  have ok := other.add_ok p big (cnt.symm ▸ room) (live.symm ▸ fresh) (costDel_mono mon)
  have step := (m.rebase (u.book.intern_ok p).1).install p big room fresh
    (u.book.intern_ok p).2.1 post
  refine ⟨_, step.1, ?_, (u.add_ok p big room fresh mon).2.2⟩
  exact le_trans (Nat.add_le_add_right
    (step.2.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))) _) ok.2.2

theorem erase_bound (u : Tagged hs hp j) {v : TaggedPhase hs (costHeap D) u.book j}
    (m : Mirror u.data v) (p : Point) (big hit) (mon : Monotone D)
    (post : (shadowRun D u.book j u.data.idx (eraseCalls u.data p big hit)).ret.data =
      costState (RecordKeys.Mutable.named u.book.tag (u.erase p big hit).ret.data.idx)) :
    let z := u.erase p big hit
    let zC := shadowRun D u.book j u.data.idx (eraseCalls u.data p big hit)
    ∃ v', Mirror z.ret.data v' ∧
      zC.time + v'.balance ≤ v.balance + (401 * Tagged.factor hs (costHeap D)) *
        ((j + 1) + (D (j ^ 4)) ^ 2) ∧
      z.time + z.ret.data.balance ≤ u.data.balance + Tagged.factor hs hp *
        ((j + 1) + (D (j ^ 4)) ^ 2) := by
  have cnt : v.count = u.data.count := by unfold TaggedPhase.count; rw [m.frame]
  have live : v.live = u.data.live := by unfold TaggedPhase.live; rw [m.frame]
  let other : Tagged hs (costHeap D) j := ⟨u.book, v, u.allocated.trans_eq cnt.symm⟩
  have ok := other.erase_ok p big (live.symm ▸ hit) (costDel_mono mon)
  have step := m.remove p big hit post
  refine ⟨_, step.1, ?_, (u.erase_ok p big hit mon).2.2⟩
  refine le_trans (Nat.add_le_add_right (step.2.trans (Nat.le_add_right _ 1)) _)
    (ok.2.2.trans (Nat.add_le_add_left ?_ _))
  rw [Nat.mul_comm 401, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have sq := costHeap_sq_bound D big
  omega

section Accounting
variable {H : Parametric.Heap V D} {X : Primal.Physical.ChartIndex.Index H}
  (S : PhysSecondary H X)

/-- The two phase balances pay different clocks. The primary may charge
both the actual tagged step and a fixed multiple of the epoch height. -/
def localCredit (cp primary fleet real shadow : ℕ) :=
  primary + fleet + cp * real + runRate S * shadow

def localRate (cp overhead realFactor shadowFactor : ℕ) :=
  cp * (realFactor + 1) + runRate S * (401 * shadowFactor) + runConst S + overhead

theorem local_step {cp overhead F G budget work nav prim aux z zC p p' f f' u u' v v' : ℕ}
    (pos : 1 ≤ budget) (total : work ≤ nav + prim + aux)
    (navigation : nav + f' ≤ f + runRate S * zC + runConst S)
    (primary : prim + p' ≤ p + cp * (z + budget))
    (other : aux ≤ overhead * budget)
    (real : z + u' ≤ u + F * budget)
    (shadow : zC + v' ≤ v + (401 * G) * budget) :
    work + localCredit S cp p' f' u' v' ≤
      localCredit S cp p f u v + localRate S cp overhead F G * budget := by
  have r := Nat.mul_le_mul_left cp real
  have c := Nat.mul_le_mul_left (runRate S) shadow
  have k := Nat.mul_le_mul_left (runConst S) pos
  unfold localCredit localRate
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one] at r c k primary ⊢
  omega

theorem local_insert {cp overhead F G work nav prim aux z zC p p' f f' u u' v v' : ℕ}
    (total : work ≤ nav + prim + aux)
    (navigation : nav + f' ≤ f + runRate S * zC + runConst S)
    (primary : prim + p' ≤ p + cp * (z + (j + 1)))
    (other : aux ≤ overhead * (j + 1))
    (real : z + u' ≤ u + F * (j + 1))
    (shadow : zC + v' ≤ v + G * (j + 1)) :
    work + localCredit S cp p' f' u' v' ≤
      localCredit S cp p f u v + localRate S cp overhead F G * (j + 1) :=
  local_step S (Nat.succ_pos _) total navigation primary other real
    (shadow.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))

/-- The local charge for a physical tagged insertion, including reloads. -/
theorem add_accounted (u : Tagged hs H.toVerticalHeap j)
    {v : TaggedPhase hs (costHeap D) u.book j} (m : Mirror u.data v)
    (p : Point) (big room fresh) (mon : Monotone D)
    {cp overhead work nav prim aux phi phi' fleet fleet' : ℕ} :
    let b' := (u.book.intern p).ret
    let calls := addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh
    let z := u.add p big room fresh
    let zC := shadowRun D b' j u.data.idx calls
    zC.ret.data = costState (recordRun H.toVerticalHeap b' j u.data.idx calls).ret.data →
    work ≤ nav + prim + aux →
    nav + fleet' ≤ fleet + runRate S * zC.time + runConst S →
    prim + phi' ≤ phi + cp * (z.time + (j + 1)) →
    aux ≤ overhead * (j + 1) →
    ∃ v', Mirror z.ret.data v' ∧
      work + localCredit S cp phi' fleet' z.ret.data.balance v'.balance ≤
        localCredit S cp phi fleet u.data.balance v.balance +
          localRate S cp overhead (Tagged.factor hs H.toVerticalHeap)
            (Tagged.factor hs (costHeap D)) * (j + 1) := by
  intro b' calls z zC post total navigation primary other
  obtain ⟨v', mirror, shadow, real⟩ := add_bound u m p big room fresh mon
    (post.trans (congrArg costState (add_result u p big room fresh)))
  exact ⟨v', mirror, local_insert S total navigation primary other real shadow⟩

theorem erase_accounted (u : Tagged hs H.toVerticalHeap j)
    {v : TaggedPhase hs (costHeap D) u.book j} (m : Mirror u.data v)
    (p : Point) (big hit) (mon : Monotone D)
    {cp overhead work nav prim aux phi phi' fleet fleet' : ℕ} :
    let calls := eraseCalls u.data p big hit
    let z := u.erase p big hit
    let zC := shadowRun D u.book j u.data.idx calls
    let budget := (j + 1) + (D (j ^ 4)) ^ 2
    zC.ret.data = costState (recordRun H.toVerticalHeap u.book j u.data.idx calls).ret.data →
    work ≤ nav + prim + aux →
    nav + fleet' ≤ fleet + runRate S * zC.time + runConst S →
    prim + phi' ≤ phi + cp * (z.time + budget) →
    aux ≤ overhead * budget →
    ∃ v', Mirror z.ret.data v' ∧
      work + localCredit S cp phi' fleet' z.ret.data.balance v'.balance ≤
        localCredit S cp phi fleet u.data.balance v.balance +
          localRate S cp overhead (Tagged.factor hs H.toVerticalHeap)
            (Tagged.factor hs (costHeap D)) * budget := by
  intro calls z zC budget post total navigation primary other
  obtain ⟨v', mirror, shadow, real⟩ := erase_bound u m p big hit mon
    (post.trans (congrArg costState (erase_result u p big hit)))
  exact ⟨v', mirror, local_step S (by unfold budget; omega) total navigation primary other real shadow⟩

theorem seed_credit (hs : Merger.Spec ops rep φ C) (cp j : ℕ) :
    localCredit S cp 0 0 (TaggedPhase.empty hs H.toVerticalHeap .empty j).balance
      (TaggedPhase.empty hs (costHeap D) .empty j).balance ≤
    (cp * symbolicFee hs H.toVerticalHeap + runRate S * symbolicFee hs (costHeap D)) *
      (2 ^ j * (j + 1)) := by
  have real := (TaggedPhase.empty hs H.toVerticalHeap .empty j).empty_bank rfl
  have shadow := (TaggedPhase.empty hs (costHeap D) .empty j).empty_bank rfl
  have more := Nat.mul_le_mul_left (2 ^ j) (Nat.le_succ j)
  rw [localCredit, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left cp (real.trans (Nat.mul_le_mul_left _ more)))
    (Nat.mul_le_mul_left _ (shadow.trans (Nat.mul_le_mul_left _ more)))

/-- The sweep cost uses the ticket subset only as an upper bound. -/
def clearRate (primary overhead : ℕ) := S.clearC + 30 + primary + 4 + 20 + 4 + 23 + overhead

theorem clear_runs {owned nav tickets prim cab : Rows 12} {primary overhead w wn wp wt wc aux : ℕ}
    (hn : nav.keys ⊆ owned.keys) (ht : tickets.keys ⊆ nav.keys)
    (hp : prim.keys ⊆ owned.keys) (hc : cab.keys ⊆ owned.keys)
    (total : w ≤ wn + wp + wt + wc + aux)
    (n : wn ≤ (S.clearC + 30) * (nav.keys.card + 1))
    (p : wp ≤ primary * (1 + prim.keys.card))
    (t : wt ≤ 4 * tickets.keys.card + 20)
    (c : wc ≤ 4 * cab.keys.card + 23) (extra : aux ≤ overhead) :
    w ≤ clearRate S primary overhead * (1 + owned.keys.card) := by
  have nm := Finset.card_le_card hn
  have tm := Finset.card_le_card (ht.trans hn)
  have pm := Finset.card_le_card hp
  have cm := Finset.card_le_card hc
  have n' := n.trans (Nat.mul_le_mul_left _ (show nav.keys.card + 1 ≤ 1 + owned.keys.card by omega))
  have p' := p.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left pm _))
  have a' := extra.trans (Nat.le_mul_of_pos_right overhead (show 0 < 1 + owned.keys.card by omega))
  unfold clearRate
  simp only [Nat.add_mul] at n' ⊢
  omega

end Accounting

/-- A primary sweep can be charged directly from its slot and metadata
counts. Both the live scan list and the slot list fit in the metadata. -/
theorem primary_clear_bound {work points slots blocks metadata rows clear C : ℕ}
    (time : work ≤ 12 * points + (clear + 2) * slots + (C + 34) * blocks + 4 * metadata + 13)
    (scan : points ≤ metadata) (directory : slots ≤ metadata) (split : rows = blocks + metadata) :
    work ≤ (clear + C + 65) * (1 + rows) := by
  have d := Nat.mul_le_mul_left clear (directory.trans (show metadata ≤ rows by omega))
  have b := Nat.mul_le_mul_left C (show blocks ≤ rows by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at time ⊢
  omega

/-- A reload certificate is indexed by the actual survivors and telescopes
the local insertion inequalities, including the potential of the last row. -/
inductive Reload (price : ℕ) : List Point → ℕ → ℕ → ℕ → Prop
  | nil (initial : ℕ) : Reload price [] initial initial 0
  | cons {xs before mid final step rest} (p : Point)
      (one : step + mid ≤ before + price) (tail : Reload price xs mid final rest) :
      Reload price (p :: xs) before final (step + rest)

theorem Reload.paid {price xs before final work} (h : Reload price xs before final work) :
    work + final ≤ before + xs.length * price := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => rw [List.length_cons, Nat.succ_mul]; omega

def growthRate (step seed clear space init overhead : ℕ) :=
  8 * (step + seed + 29 + clear * (space + 1) + init + overhead)

/-- The boundary scan, three sweeps, initialization and reload all spend
the same released bank. The new epoch starts with zero growth deposit. -/
theorem rebuild_paid {j n count rows step seed clear space init overhead : ℕ}
    {xs : List Point} {work scan sweeps setup reload aux initial final : ℕ}
    (big : 256 ≤ j) (edge : n = 2 ^ (j + 1)) (fits : count ≤ n)
    (length : xs.length ≤ count) (size : rows ≤ space * (1 + n))
    (total : work ≤ scan + sweeps + setup + reload + aux)
    (read : scan ≤ 21 * count + 8) (release : sweeps ≤ clear * (1 + rows))
    (start : setup ≤ init * (1 + n)) (other : aux ≤ overhead * (1 + n))
    (base : initial ≤ seed * (2 ^ (j + 1) * (j + 1 + 1)))
    (load : Reload (step * (j + 1 + 1)) xs initial final reload) :
    work + final + growthRate step seed clear space init overhead * growthBank (j + 1) n ≤
      growthRate step seed clear space init overhead * growthBank j n := by
  obtain ⟨funds, zero⟩ := growth_release big edge
  rw [zero, Nat.mul_zero, Nat.add_zero]
  rw [← edge] at funds base
  have linear : 1 + n ≤ 8 * growthBank j n := by omega
  have batch : n * (j + 1 + 1) ≤ 8 * growthBank j n := by omega
  have first := base.trans (Nat.mul_le_mul_left _ batch)
  have last := load.paid
  rw [Nat.mul_left_comm xs.length] at last
  have steps := Nat.mul_le_mul_left step
    ((Nat.mul_le_mul_right (j + 1 + 1) (length.trans fits)).trans batch)
  have bound : 1 + rows ≤ (space + 1) * (8 * growthBank j n) := by
    have a := size.trans (Nat.mul_le_mul_left _ linear)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have cleanup := release.trans (Nat.mul_le_mul_left _ bound)
  have initPaid := start.trans (Nat.mul_le_mul_left _ linear)
  have auxPaid := other.trans (Nat.mul_le_mul_left _ linear)
  unfold growthRate
  rw [Nat.mul_comm 8, Nat.mul_assoc]
  simp only [Nat.add_mul, Nat.mul_assoc] at cleanup ⊢
  omega

/-- The physical scan and the kernel scan have equal lengths by set
equality and uniqueness. This cost argument does not require a common
enumeration order. The model equality of a reload is a separate obligation. -/
theorem kernel_rebuild_paid {State : ℕ → Type} {K : EpochUpdates State D}
    (u : State j) (big : 256 ≤ j) (n : ℕ) (fits : K.count u ≤ n) (edge : n = 2 ^ (j + 1))
    {rows step seed clear space init overhead : ℕ} {xs : List Point}
    {work scan sweeps setup reload aux initial final : ℕ}
    (unique : xs.Nodup) (live : xs.toFinset = K.lines u)
    (size : rows ≤ space * (1 + n))
    (total : work ≤ scan + sweeps + setup + reload + aux)
    (read : scan ≤ 21 * K.count u + 8) (release : sweeps ≤ clear * (1 + rows))
    (start : setup ≤ init * (1 + n)) (other : aux ≤ overhead * (1 + n))
    (base : initial ≤ seed * (2 ^ (j + 1) * (j + 1 + 1)))
    (load : Reload (step * (j + 1 + 1)) xs initial final reload) :
    let z := K.rebuild u big n fits edge
    let G := growthRate step seed clear space init overhead
    K.count z.ret ≤ n ∧ K.lines z.ret = K.lines u ∧
      z.time + K.potential z.ret ≤ K.rebuildFactor * growthBank j n ∧
      work + final + G * growthBank (j + 1) n ≤ G * growthBank j n := by
  obtain ⟨nd, same, length, _⟩ := K.scan_ok u big
  have len : xs.length ≤ K.count u := by
    rw [← List.toFinset_card_of_nodup unique, live, ← same, List.toFinset_card_of_nodup nd]
    exact length
  obtain ⟨cnt, visible, paid⟩ := K.rebuild_ok u big n fits edge
  exact ⟨cnt, visible, paid, rebuild_paid big edge fits len size total read release start other base load⟩

/-- The lazy initial state carries zero credit even though a logical
epoch at exponent 256 has an initial allowance. -/
def credit (G j n balance : ℕ) :=
  if n = 0 then 0 else balance + G * growthBank j n

def startup (seed : ℕ) := seed * (2 ^ 256 * 257)

def rate (D : ℕ → ℕ) (step seed G : ℕ) :=
  startup seed + 257 * (step + G) + step * (D (256 ^ 4)) ^ 2 + 10

theorem credit_cover {G seed j n old : ℕ} (initial : n = 0 → old ≤ startup seed) :
    old + G * growthBank j n ≤ credit G j n old + startup seed := by
  by_cases zero : n = 0
  · simpa [credit, zero, growthBank] using initial zero
  · simp [credit, zero]

theorem insert_runs (D : ℕ → ℕ) {G seed j n old mid final step work localWork tail : ℕ}
    (level : j = epochIndex n) (initial : n = 0 → old ≤ startup seed)
    (total : work ≤ localWork + tail)
    (localPay : localWork + mid ≤ old + step * (j + 1))
    (finish : tail + final + G * growthBank (epochIndex (n + 1)) (n + 1) ≤
      mid + G * growthBank j (n + 1)) :
    work + credit G (epochIndex (n + 1)) (n + 1) final ≤
      credit G j n old + rate D step seed G * logBudget (n + 1) := by
  have lg := (congrArg (· + 1) level).le.trans ((epochIndex_log n).trans
    (Nat.mul_le_mul_left 257 (Rebuild.logBudget_mono (Nat.le_succ n))))
  have deposit := Nat.mul_le_mul_left G (growth_deposit j n)
  have oldPay := credit_cover (G := G) (j := j) initial
  have pos : 1 ≤ logBudget (n + 1) := Nat.le_add_right ..
  have seedPay := Nat.le_mul_of_pos_right (startup seed) pos
  have stepPay := Nat.mul_le_mul_left (step + G) lg
  rw [credit, ite_eq_right (Nat.succ_ne_zero _)]
  unfold rate
  rw [Nat.mul_comm 257 (step + G)]
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at stepPay deposit localPay ⊢
  omega

theorem delete_runs {D : ℕ → ℕ} (mon : Monotone D) {G seed j n old final step work : ℕ}
    (level : j = epochIndex n) (initial : n = 0 → old ≤ startup seed)
    (localPay : work + final ≤ old + step * ((j + 1) + (D (j ^ 4)) ^ 2)) :
    work + credit G j n final ≤ credit G j n old +
      rate D step seed G * (Parametric.boost D n + logBudget (n + 1)) := by
  let B := Parametric.boost D n + logBudget (n + 1)
  have pos : 1 ≤ logBudget (n + 1) := Nat.le_add_right ..
  have lg := (congrArg (· + 1) level).le.trans (epochIndex_log n)
  have cap := Historical.exact_cap n mon
  rw [← level] at cap
  have budget : (j + 1) + (D (j ^ 4)) ^ 2 ≤ (257 + (D (256 ^ 4)) ^ 2) * B := by
    have p : 1 ≤ B := pos.trans (Nat.le_add_left ..)
    have mul := Nat.le_mul_of_pos_right ((D (256 ^ 4)) ^ 2) p
    rw [Nat.add_mul]
    unfold B Parametric.boost at *
    omega
  have upper : credit G j n final ≤ final + G * growthBank j n := by
    unfold credit; split <;> omega
  have oldPay := credit_cover (G := G) (j := j) initial
  have scaled := Nat.mul_le_mul_left step budget
  have start := Nat.le_mul_of_pos_right (startup seed) (show 1 ≤ B from pos.trans (Nat.le_add_left ..))
  change _ ≤ _ + rate D step seed G * B
  unfold rate
  rw [Nat.mul_comm 257 (step + G)]
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_add] at scaled localPay ⊢
  omega

theorem finish_regular {j n : ℕ} (level : j = epochIndex n)
    (inside : n + 1 ≠ 2 ^ (j + 1)) (G mid : ℕ) :
    0 + mid + G * growthBank (epochIndex (n + 1)) (n + 1) ≤
      mid + G * growthBank j (n + 1) := by
  subst j
  rcases epochIndex_step n with eq | ⟨edge, _⟩
  · rw [eq, Nat.zero_add]
  · exact (inside edge).elim

theorem finish_boundary {G j n tail final : ℕ} (big : 256 ≤ j) (edge : n + 1 = 2 ^ (j + 1))
    (paid : tail + final + G * growthBank (j + 1) (n + 1) ≤ G * growthBank j (n + 1))
    (mid : ℕ) :
    tail + final + G * growthBank (epochIndex (n + 1)) (n + 1) ≤
      mid + G * growthBank j (n + 1) := by
  rw [index_at_boundary big edge]
  exact paid.trans (Nat.le_add_left ..)

section Space
variable {H : Parametric.Heap V D} {X : Primal.Physical.ChartIndex.Index H}
  {S : PhysSecondary H X}

/-- Each line has its own ticket, even when the epoch has tombstones. -/
theorem lines_le_tickets
    {c e addr loExt hiExt loBnd hiBnd tk pg point tag tickets nav res lines slot
      root nodes lineHead order lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tk pg point tag tickets nav
      res lines slot root nodes lineHead order lineOrder m) :
    lines.card ≤ tickets.keys.card := by
  apply Finset.card_le_card_of_injOn tk
  · intro i hi
    obtain ⟨_, _, _, ⟨row, rd, _⟩, _⟩ := hn.lineBounds i hi
    exact Finmap.mem_of_lookup_eq_some rd
  · intro i hi k hk eq
    obtain ⟨_, _, _, ⟨u, ru, x, y, _⟩, _⟩ := hn.lineBounds i hi
    obtain ⟨_, _, _, ⟨v, rv, x', y', _⟩, _⟩ := hn.lineBounds k hk
    rw [eq, rv] at ru
    obtain rfl := Option.some.inj ru
    exact hn.bkt.pointInj i k ((hn.liveLines i).mpr hi) ((hn.liveLines k).mpr hk)
      (Prod.ext (Word.scalar.inj (x.symm.trans x')) (Word.scalar.inj (y.symm.trans y')))

/-- The cost heap stores exactly one plus the history for each resident.
Consequently its symbolic word bound controls the physical fleet capacity
even when the original abstract heap uses fewer words. -/
theorem Mirror.metrics (m : Mirror s t) :
    let rt := RecordKeys.Root.named b.tag s.idx.tree.root
    rootRouteUnits rt + ((rootNodes rt).toFinset.card +
      fleetHistory (rootNodes rt).toFinset s.idx.db) ≤ t.idx.words (costHeap D) t.count := by
  have tree : RecordKeys.Root.named b.tag t.idx.tree.root =
      RecordKeys.Root.named b.tag s.idx.tree.root :=
    congrArg (fun z => z.tree.root) m.index
  have db : t.idx.db = shadowDB s.idx.db := congrArg (fun z => z.db) m.index
  dsimp only
  rw [← tree, rootRouteUnits_named, rootNodes_named]
  let U := t.idx.tree.root.nodes.toFinset
  have hsum : U.card + fleetHistory U s.idx.db ≤
      ∑ i ∈ U, Seed.words (costHeap D) (t.idx.db.heaps i) := by
    have ones : U.card = ∑ _i ∈ U, (1 : ℕ) := by simp
    rw [ones, fleetHistory, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [db]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  unfold Sentinels.Symbolic.Mutable.words
  exact Nat.add_le_add (by omega) hsum

def shadowSpace (hs : Merger.Spec ops rep φ C) (D : ℕ → ℕ) :=
  1000000 * ((costHeap D).factor + (Dynamic.OptimalPrimary hs).factor +
    (BlockState.primary hs).factor + 1) + 10

def navSpace (S : PhysSecondary H X) (hs : Merger.Spec ops rep φ C) :=
  14 + (1 + S.spaceC) * shadowSpace hs D

theorem nav_space (u : Tagged hs H.toVerticalHeap j)
    {v : TaggedPhase hs (costHeap D) u.book j} (mirror : Mirror u.data v) (big : 256 ≤ j)
    {c e addr loExt hiExt loBnd hiBnd tk pg point tickets nav res lines slot
      root nodes lineHead order lineOrder ttRoot ttCount ttPow allHead ts}
    (book : TicketRep12 tickets u.book ttRoot ttCount ttPow allHead ts)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tk pg point u.book.tag tickets nav
      res lines slot root nodes lineHead order lineOrder
      (RecordKeys.Mutable.named u.book.tag u.data.idx)) :
    nonFleet nav res slot + fleetCap res slot ≤ navSpace S hs * (u.data.count + 2 ^ j + 1) := by
  have cap := fleetCap_eq_history hn.bkt _ hn.resEq
    (fun i hi => (hn.liveHeads i).mpr (List.mem_toFinset.mp hi))
  have nf := hn.nonFleet_le
  have tkBound := book.card_le u.allocated
  have lineBound := lines_le_tickets hn
  have words : v.idx.words (costHeap D) v.count ≤ shadowSpace hs D * (u.data.count + 2 ^ j + 1) := by
    have limit := v.storage big
    have count : v.count = u.data.count := by unfold TaggedPhase.count; rw [mirror.frame]
    rw [← count]
    exact le_trans (by unfold TaggedPhase.words; omega : v.idx.words (costHeap D) v.count ≤ v.words) limit
  have metrics := mirror.metrics.trans words
  dsimp only [RecordKeys.Mutable.named, RecordKeys.State.named] at cap nf
  rw [cap, ← Nat.mul_add]
  have scaled := Nat.mul_le_mul_left S.spaceC metrics
  rw [navSpace, Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_add S.spaceC (rootRouteUnits _)] at scaled
  have pos : 0 < (2 : ℕ) ^ j := by positivity
  omega

def spaceC (cab primary navigation : ℕ) :=
  1 + cab + (primary + navigation) * (2 ^ 256 + 3)

/-- The capacity premise also covers the intermediate state just before
the boundary sweep, where count has advanced but the exponent has not. -/
theorem space_at {owned cab nav prim : Rows 12} {a : ℕ} {row : Fin 12 → Word}
    {n count B P N : ℕ}
    (split : owned = (cab ∪ nav ∪ prim).insert a row)
    (cap : 2 ^ j ≤ 2 ^ 256 + n) (fits : count ≤ n)
    (cabinet : cab.keys.card ≤ B) (primary : prim.keys.card ≤ P * (count + 2 ^ j))
    (navigation : nav.keys.card ≤ N * (count + 2 ^ j + 1)) :
    owned.keys.card ≤ spaceC B P N * (1 + n) := by
  have span : count + 2 ^ j + 1 ≤ (2 ^ 256 + 3) * (1 + n) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  have p := primary.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans span))
  have q := navigation.trans (Nat.mul_le_mul_left _ span)
  have first := Nat.le_mul_of_pos_right (1 + B) (show 0 < 1 + n by omega)
  rw [split, PolyNavAlloc.rows_keys_insert, Finmap.keys_union, Finmap.keys_union]
  have h1 := Finset.card_insert_le a (cab.keys ∪ nav.keys ∪ prim.keys)
  have h2 := Finset.card_union_le (cab.keys ∪ nav.keys) prim.keys
  have h3 := Finset.card_union_le cab.keys nav.keys
  rw [spaceC, Nat.add_mul, Nat.mul_assoc, Nat.add_mul P N]
  omega

theorem live_space {owned cab nav prim : Rows 12} {a : ℕ} {row : Fin 12 → Word}
    {n count B P N : ℕ}
    (split : owned = (cab ∪ nav ∪ prim).insert a row)
    (level : j = epochIndex n) (fits : count ≤ n)
    (cabinet : cab.keys.card ≤ B) (primary : prim.keys.card ≤ P * (count + 2 ^ j))
    (navigation : nav.keys.card ≤ N * (count + 2 ^ j + 1)) :
    owned.keys.card ≤ spaceC B P N * (1 + n) := by
  exact space_at split (level ▸ epochIndex_space n) fits cabinet primary navigation

theorem space_before_sweep {owned cab nav prim : Rows 12} {a : ℕ} {row : Fin 12 → Word}
    {n count B P N : ℕ}
    (split : owned = (cab ∪ nav ∪ prim).insert a row)
    (edge : n = 2 ^ (j + 1)) (fits : count ≤ n)
    (cabinet : cab.keys.card ≤ B) (primary : prim.keys.card ≤ P * (count + 2 ^ j))
    (navigation : nav.keys.card ≤ N * (count + 2 ^ j + 1)) :
    owned.keys.card ≤ spaceC B P N * (1 + n) := by
  have cap : 2 ^ j ≤ n := by rw [edge, pow_succ]; omega
  exact space_at split (cap.trans (Nat.le_add_left ..)) fits cabinet primary navigation

/-- The scan temporarily coexists with the old epoch. During the reload
the unconsumed suffix of the scan remains in the frame. -/
theorem rebuild_peak {n oldRate newRate oldSize freshPeak frame remaining scanned : ℕ}
    (old : oldSize ≤ oldRate * (1 + n) + frame)
    (length : scanned ≤ n) (suffix : remaining ≤ scanned)
    (reload : freshPeak ≤ newRate * (1 + n) + (remaining + frame)) :
    max (oldSize + scanned) freshPeak ≤ (max oldRate newRate + 1) * (1 + n) + frame := by
  have x := Nat.mul_le_mul_right (1 + n) (le_max_left oldRate newRate)
  have y := Nat.mul_le_mul_right (1 + n) (le_max_right oldRate newRate)
  rw [Nat.add_mul, Nat.one_mul]
  omega

def peakRate (S : PhysSecondary H X) (frame nav arcs : ℕ) :=
  frame + (2 * S.spaceC + 9) * nav + nav + S.spaceC * arcs + nav + S.spaceC + 100

theorem runPeak_le {E : RunContext} {a b : RunImage S} {frame : Rows 12}
    {n F N A arcs : ℕ} (extra : E.frame.keys.card ≤ F * (1 + n) + frame.keys.card)
    (nf : b.nf ≤ N * (1 + n)) (reserve : a.reserve ≤ N * (1 + n))
    (volume : arcs ≤ A * (1 + n)) (lines : E.lines.card ≤ N * (1 + n)) :
    runPeak E a b arcs ≤ peakRate S F N A * (1 + n) + frame.keys.card := by
  have h1 := Nat.mul_le_mul_left (2 * S.spaceC + 9) nf
  have h2 := Nat.mul_le_mul_left S.spaceC volume
  have h3 := Nat.le_mul_of_pos_right S.spaceC (show 0 < 1 + n by omega)
  unfold runPeak peakRate
  simp only [Nat.add_mul, Nat.mul_assoc] at h1 ⊢
  omega

end Space
end DCH.Unified.Bootstrap.FunctorEpoch
