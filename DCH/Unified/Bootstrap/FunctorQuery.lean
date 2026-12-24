module

public import DCH.Unified.Bootstrap.PolyNavRun
public import DCH.Unified.Bootstrap.PrimaryTicket
import Mathlib.Tactic

/-! Query projection and the stable header of a bootstrap round. The navigation
heap already includes the ticket dictionary. The cabinet and primary rows
can therefore be framed around it without counting the tickets twice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.FunctorQuery
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Outer.Catalog Sentinels.Symbolic PolyNav PolyFleet Cabinet PrimaryTicket
open RecordKeys.VerticalPathMachine (Kept)
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}
  {S : PhysSecondary hp X} {h h' body owned owned' : Rows 12} {r a n : ℕ}

def Subheap (u v : Rows 12) := ∀ i row, u.lookup i = some row → v.lookup i = some row

theorem Subheap.project {u v} (sub : Subheap u v) :
    Kept (Barrier.projectN 8 u) (Barrier.projectN 8 v) := by
  intro i row rd
  rw [Barrier.projectN_lookup] at rd ⊢
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp rd
  rw [sub i w hw]; rfl

theorem Subheap.closed {u v root} (sub : Subheap u v)
    (ok : ChartIndex.Closed (Barrier.projectN 8 u) root) :
    ChartIndex.Closed (Barrier.projectN 8 v) root := by
  obtain ⟨A, keys, ptr, rows⟩ := ok
  have keep := sub.project
  refine ⟨A, ?_, ptr, ?_⟩
  · intro i hi
    obtain ⟨w, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (keys hi))
    exact Finmap.mem_of_lookup_eq_some (keep _ _ rd)
  · intro i hi row rd
    obtain ⟨w, hw⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (keys hi))
    obtain rfl := Option.some.inj ((keep _ _ hw).symm.trans rd)
    exact rows i hi w hw

theorem subheap_parts {cab nav prim : Rows 12} {row : Fin 12 → Word}
    (split : owned = (cab ∪ nav ∪ prim).insert a row)
    (fresh : a ∉ nav) (dis : cab.Disjoint nav) : Subheap nav owned := by
  intro i w rd
  have hi : i ∈ nav := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)
  have ne : i ≠ a := fun eq => fresh (eq ▸ hi)
  rw [split, Finmap.lookup_insert_of_ne _ ne,
    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hi)),
    Finmap.lookup_union_right (fun hc => dis i hc hi), rd]

section Navigation
variable {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets nav res lines slot
  root nodes lineHead order lineOrder} {j : ℕ} {idx : Sentinels.Symbolic.Mutable V}

theorem navRep_to_layer {B : Finset Point}
    (geom : QueryRep j hp.toVerticalHeap B tag idx)
    (rep : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets nav
      res lines slot root nodes lineHead order lineOrder (RecordKeys.Mutable.named tag idx))
    (sub : Subheap nav owned) :
    ChartIndex.Layer (derefIndex X) j idx tag (Barrier.projectN 8 owned) root :=
  ChartIndex.Layer.mono (rep.toLayer geom) sub.project

theorem round_at {M : PhysMerger} {dir : Primal.Stores.Directional hp} {mon : Monotone D}
    (s : (Tagged.kernel M.toMergerSpec hp dir mon).Store)
    (rep : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point s.data.book.tag
      tickets nav res lines slot root nodes lineHead order lineOrder
      (RecordKeys.Mutable.named s.data.book.tag s.data.data.idx))
    (sub : Subheap nav owned) :
    (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon).At
      (Barrier.projectN 8 owned) root s s.live :=
  navRep_to_layer (s.data.data.queries s.large) rep sub

theorem headerSafe_of_navRep {m} {row : Fin 12 → Word} {cab : Rows 12}
    {B : ℕ} {bank : Fin (8 * B) → Word} {xs}
    (rep : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets nav
      res lines slot root nodes lineHead order lineOrder m)
    (sub : Subheap nav owned) (rd : owned.lookup a = some row) (query : row 0 = root)
    (chain : ChainAt cab (row 1) xs bank) (arena : row 2 = nodes) :
    HeaderSafe owned a := by
  have closed := sub.closed rep.closed_root
  refine ⟨row, rd, ?_, ?_, ?_, ?_, query.symm ▸ closed⟩
  · intro x
    rw [query]
    have tree := rep.tree
    cases eq : m.tree.root with
    | empty => rw [eq] at tree; rw [show root = .nil from tree]; simp
    | live k t => rw [eq] at tree; rw [tree.1]; simp
  · rw [chain.front_eq]; cases xs <;> simp
  · rw [query, arena, rep.nodeArHead]
    have tree := rep.tree
    have keys := rep.nodeOrderPerm.2
    cases eq : m.tree.root with
    | empty =>
      rw [eq] at keys
      have hz : order = [] := by simpa [rootNodes] using keys
      simp [hz]
    | live k t => rw [eq] at tree; simp [tree.1]
  · intro i ptr
    obtain ⟨A, keys, ptrs, _⟩ := closed
    rw [Barrier.projectN_keys] at keys
    exact keys (ptrs i (query.symm.trans ptr))

/-- Only non-resident metadata fields 6 through 9 remain to be checked.
In particular the ticket links in 7 through 9 may point into the primary. -/
theorem nav_closed10 {m} {targets : Finset ℕ}
    (rep : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets nav
      res lines slot root nodes lineHead order lineOrder m)
    (inc : nav.keys ⊆ targets)
    (extra : ∀ i row, nav.lookup i = some row → i ∉ fleetKeys res slot →
      ∀ f : Fin 10, 6 ≤ f.val → ChartIndex.Within targets (row (Fin.castAdd 2 f))) :
    Closed10 targets nav := by
  intro i row rd f k ptr
  by_cases low : f.val < 6
  · exact inc (rep.bkt.closed6 i row rd ⟨f.val, low⟩ k ptr)
  by_cases mem : i ∈ fleetKeys res slot
  · obtain ⟨s, hs, hi⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨w, hw⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    obtain rfl := Option.some.inj ((rep.bkt.fleet.sub s hs i w hw).symm.trans rd)
    have ok : i = (slot s).header → f ≠ 3 ∧ f ≠ 5 := by omega
    have hit := (S.closed_ptrs (rep.bkt.fleet.slots s hs) i w hw f ok k ptr).1
    exact inc (rep.bkt.fleet.keys_sub (Finset.mem_biUnion.mpr ⟨s, hs, hit⟩))
  · exact extra i row rd mem f (by omega) k ptr

end Navigation

def Attached (h : Rows 12) (r a : ℕ) :=
  ∃ row, h.lookup r = some row ∧ row 1 = .ptr a ∧ row 2 = .ptr a

def Spare (row : Fin 12 → Word) :=
  row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil

/-- The body predicate can retain all update invariants. It sees only the
three inner links, so outer field changes preserve it definitionally. -/
def BridgeAt (P : Rows 12 → Word → Word → Word → Prop) (n : ℕ)
    (h : Rows 12) (r a : ℕ) (owned : Rows 12) :=
  Attached h r a ∧ ∃ body row, a ∉ body ∧ owned = Finmap.insert a row body ∧
    r ∉ owned.keys ∧ row 4 = .scalar n ∧ Spare row ∧ P body (row 0) (row 1) (row 2)

variable {P : Rows 12 → Word → Word → Word → Prop}

theorem at_congr (ok : BridgeAt P n h r a owned) (link : Attached h' r a)
    (same : ∀ i, i ≠ a → owned'.lookup i = owned.lookup i)
    (edit : ∀ oldA, owned.lookup a = some oldA →
      ∃ newA, owned'.lookup a = some newA ∧
        ∀ f : Fin 12, f ≠ 3 → f ≠ 5 → f ≠ 10 → f ≠ 11 → newA f = oldA f) :
    BridgeAt P n h' r a owned' := by
  obtain ⟨_, b, row, fresh, rfl, out, hist, spare, pay⟩ := ok
  obtain ⟨w, rd, eq⟩ := edit row (Finmap.lookup_insert _)
  have split : owned' = b.insert a w := by
    apply Finmap.ext_lookup
    intro i
    by_cases hi : i = a
    · subst i; rw [rd, Finmap.lookup_insert]
    · rw [same i hi, Finmap.lookup_insert_of_ne _ hi, Finmap.lookup_insert_of_ne _ hi]
  refine ⟨link, b, w, fresh, split, ?_, (eq 4 (by decide) (by decide) (by decide) (by decide)).trans hist,
    ?_, ?_⟩
  · rw [split, PolyNavAlloc.rows_keys_insert]
    rwa [PolyNavAlloc.rows_keys_insert] at out
  · unfold Spare
    simpa [eq, Spare] using spare
  · simpa [eq] using pay

theorem closed10_union {targets : Finset ℕ} {u v : Rows 12}
    (left : Closed10 targets u) (right : Closed10 targets v) : Closed10 targets (u ∪ v) := by
  intro i row rd
  by_cases hi : i ∈ u
  · rw [Finmap.lookup_union_left hi] at rd; exact left i row rd
  · rw [Finmap.lookup_union_right hi] at rd; exact right i row rd

theorem cabinet_closed {cab : Rows 12} {B : ℕ} {xs w} {bank : Fin (8 * B) → Word}
    {targets : Finset ℕ} (chain : ChainAt cab w xs bank) (keys : cab.keys = xs.toFinset)
    (inc : cab.keys ⊆ targets) (safe : ∀ i, ChartIndex.Within targets (bank i)) :
    ChartIndex.Within targets w ∧ Closed10 targets cab := by
  rw [keys] at inc
  constructor
  · intro k ptr
    exact inc (List.mem_toFinset.mpr (Arena.front_mem (ptr.symm.trans chain.front_eq)))
  · intro i row rd
    exact chain.closed_ptrs inc safe i (List.mem_toFinset.mp
      (keys ▸ Finmap.mem_of_lookup_eq_some rd)) row rd

theorem closed_ptrs_union {row : Fin 12 → Word}
    (split : owned = body.insert a row) (fresh : a ∉ body)
    (closed : Closed10 body.keys body) (hist : row 4 = .scalar n) (spare : Spare row)
    (root : ChartIndex.Within body.keys (row 0)) (cab : ChartIndex.Within body.keys (row 1))
    (arena : ChartIndex.Within body.keys (row 2)) :
    ∀ i w, owned.lookup i = some w →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ k, w (Fin.castAdd 2 f) = .ptr k → k ∈ owned.keys ∧ k ≠ a := by
  subst owned
  intro i w rd f allow k ptr
  suffices mem : k ∈ body.keys by
    rw [PolyNavAlloc.rows_keys_insert]
    exact ⟨Finset.mem_insert_of_mem mem, fun eq => fresh (eq ▸ Finmap.mem_keys.mp mem)⟩
  by_cases hi : i = a
  · subst i
    rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    obtain ⟨h3, h5⟩ := allow rfl
    obtain ⟨s6,s7,s8,s9⟩ := spare
    fin_cases f
    · exact root k ptr
    · exact cab k ptr
    · exact arena k ptr
    · exact (h3 rfl).elim
    · cases hist.symm.trans ptr
    · exact (h5 rfl).elim
    · cases s6.symm.trans ptr
    · cases s7.symm.trans ptr
    · cases s8.symm.trans ptr
    · cases s9.symm.trans ptr
  · rw [Finmap.lookup_insert_of_ne _ hi] at rd
    exact closed i w rd f k ptr

/-- Both creation and reset have the same singleton representation. -/
def EmptyAt := BridgeAt (fun b x y z => b = ∅ ∧ x = .nil ∧ y = .nil ∧ z = .nil) 0

theorem EmptyAt.keys (ok : EmptyAt h r a owned) : owned.keys = {a} := by
  obtain ⟨_, _, row, _, rfl, _, _, _, rfl, _⟩ := ok
  simp [PolyNavAlloc.rows_keys_insert]

theorem EmptyAt.safe (ok : EmptyAt h r a owned) : HeaderSafe owned a := by
  obtain ⟨_, _, row, _, rfl, _, _, _, rfl, x, y, z⟩ := ok
  refine ⟨row, Finmap.lookup_insert _, by simp [x], by simp [y], fun _ => z,
    by simp [x], ∅, Finset.empty_subset _, ?_, by simp⟩
  intro i ptr
  simp [x] at ptr

theorem EmptyAt.closed_ptrs (ok : EmptyAt h r a owned) :
    ∀ i w, owned.lookup i = some w →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ k, w (Fin.castAdd 2 f) = .ptr k → k ∈ owned.keys ∧ k ≠ a := by
  obtain ⟨_, _, row, fresh, split, _, hist, spare, rfl, x, y, z⟩ := ok
  exact closed_ptrs_union split fresh (by simp [Closed10]) hist spare
    (by simp [ChartIndex.Within, x]) (by simp [ChartIndex.Within, y])
    (by simp [ChartIndex.Within, z])

theorem empty_layer (X : ChartIndex.Index hp) (j : ℕ) (tag : Point → ℕ) (u : Rows 4) :
    ChartIndex.Layer (derefIndex X) j (Sentinels.Symbolic.empty hp.toVerticalHeap) tag u .nil := by
  refine ⟨fun _ => 0, fun _ => ∅, rfl, ?_⟩
  intro i hi
  rcases hi with ⟨_, hi⟩ | ⟨_, hi⟩ <;> exact (List.not_mem_nil hi).elim

theorem empty_spec (M : PhysMerger) (dir : Primal.Stores.Directional hp) (mon : Monotone D) :
    let K := Tagged.kernel M.toMergerSpec hp dir mon
    let s := (K.heap mon).empty
    s.history = 0 ∧ s.exponent = 256 ∧ s.live = ∅ ∧ s.credit = 0 ∧
      (K.heap mon).rep s ∅ 0 := by
  exact ⟨rfl, rfl, (Tagged.init_ok M.toMergerSpec hp.toVerticalHeap 256 le_rfl).2.1,
    rfl, (EpochKernel.heap _ mon).empty_rep⟩

theorem EmptyAt.header_mem (ok : EmptyAt h r a owned) (M : PhysMerger)
    (X : ChartIndex.Index hp) (dir : Primal.Stores.Directional hp) (mon : Monotone D) :
    a ∈ owned.keys ∧ r ∉ owned.keys ∧ Attached h r a ∧
    ∃ row, owned.lookup a = some row ∧ row 4 = .scalar 0 ∧
      (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon).At
        (Barrier.projectN 8 owned) (row 0)
        ((Tagged.kernel M.toMergerSpec hp dir mon).heap mon).empty ∅ := by
  have mem : a ∈ owned.keys := by simp [ok.keys]
  obtain ⟨link, _, row, _, rfl, out, hist, _, _, x, _⟩ := ok
  refine ⟨mem, out, link, row, Finmap.lookup_insert _, ?_, ?_⟩
  · simpa using hist
  · rw [x]
    exact empty_layer X 256 TicketBook.empty.tag _

def create {R : ℕ} (width : 9 ≤ R) : Routine R 12 :=
  RegisterMap.program (createHeader 0) (Fin.castLEEmb (by unfold Cabinet.R; omega))

private theorem singleton_attached {frame : Rows 12} {row : Fin 12 → Word}
    (link : Attached frame r a) (ne : r ≠ a)
    (x : row 0 = .nil) (y : row 1 = .nil) (z : row 2 = .nil)
    (hist : row 4 = .scalar 0) (spare : Spare row) :
    EmptyAt ((∅ : Rows 12).insert a row ∪ frame) r a ((∅ : Rows 12).insert a row) := by
  obtain ⟨w, rd, p, q⟩ := link
  refine ⟨⟨w, ?_, p, q⟩, ∅, row, Finmap.notMem_empty, rfl, ?_, by simpa using hist, spare, rfl, x, y, z⟩
  · rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, ne, Finmap.notMem_empty]), rd]
  · simp [PolyNavAlloc.rows_keys_insert, ne]

theorem create_runs {R spaceC rate : ℕ} (width : 9 ≤ R) (peak : 1 ≤ spaceC) (pay : 10 ≤ rate)
    (s : Store R 12) (frame : Rows 12) (r : ℕ) (rRow : Fin 12 → Word)
    (heap : s.heap = frame) (read : frame.lookup r = some rRow)
    (ptr : s.reg ⟨0, by omega⟩ = .ptr r) :
    ∃ t a owned work,
      (create width).Runs s t work (spaceC + frame.keys.card) ∧
      t.heap = owned ∪ (frame.insert r (Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a))) ∧
      owned.Disjoint frame ∧ EmptyAt t.heap r a owned ∧
      (∃ row, owned.lookup a = some row ∧
        row 3 = .nil ∧ row 5 = .nil ∧ row 10 = .nil ∧ row 11 = .nil) ∧
      t.reg ⟨0, by omega⟩ = .ptr r ∧ work ≤ rate := by
  let emb := Fin.castLEEmb (show Cabinet.R 0 ≤ R by unfold Cabinet.R; omega)
  obtain ⟨u, a, b, run, out, dis, eq, _, fresh, reg, _⟩ :=
    createHeader_runs 0 ⟨s.reg ∘ emb, s.heap⟩ frame r rRow heap read ptr
  obtain ⟨t, go, final, inside, _⟩ := PolyNavAlloc.regMap_emb_runs _ emb s run
  subst b
  refine ⟨t, a, _, 10, go.mono le_rfl (by omega), final.trans out, dis, ?_,
    ⟨blankHeaderRow, Finmap.lookup_insert _, rfl, rfl, rfl, rfl⟩, (inside (rNode 0)).trans reg, pay⟩
  rw [final, out]
  exact singleton_attached ⟨_, Finmap.lookup_insert _, by simp, by simp⟩
    (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some read)) rfl rfl rfl rfl ⟨rfl,rfl,rfl,rfl⟩

/-- Freeing the cabinet before primary reclamation makes room for its
one scratch allocation. The bank was already loaded into registers. -/
theorem free_first {B K : ℕ} (s : Store (Cabinet.R B) 12)
    {frame cab : Rows 12} {row : Fin 12 → Word} {xs : List ℕ} {bank : Fin (8 * K) → Word}
    (heap : s.heap = cab ∪ frame.insert a row) (dis : cab.Disjoint (frame.insert a row))
    (ptr : s.reg (rHdr B) = .ptr a)
    (chain : ChainAt cab (row 1) xs bank) (keys : xs.toFinset = cab.keys) (nd : xs.Nodup) :
    ∃ t, (freeCabinet B).Runs s t (4 * cab.keys.card + 10) s.size ∧
      t.heap = frame.insert a (Function.update row 1 .nil) ∧
      t.reg (rHdr B) = .ptr a ∧ t.size + K = s.size := by
  have absent : a ∉ cab := fun m => dis a m (Finmap.mem_insert.mpr (.inl rfl))
  have rd : s.heap.lookup a = some row := by
    rw [heap, Finmap.lookup_union_right absent, Finmap.lookup_insert]
  have miss : a ∉ xs := fun m => absent (Finmap.mem_keys.mp (keys ▸ List.mem_toFinset.mpr m))
  obtain ⟨u, go, hu, _, pu⟩ := freeCabinet_runs B s ptr rd miss nd
    (by rw [heap]; exact spineAt_union_left chain.spine0) chain.front_eq
  rw [heap, clearedRows_union_disjoint dis keys, Finmap.insert_insert] at hu
  have card : cab.keys.card = xs.length := by rw [← keys, List.toFinset_card_of_nodup nd]
  refine ⟨u, card.symm ▸ go, hu, pu, ?_⟩
  unfold Store.size
  rw [heap, rows_union_card dis, hu, PolyNavAlloc.rows_keys_insert,
    PolyNavAlloc.rows_keys_insert, card, chain.length, Nat.add_comm]

/-- Embed the six-register sweep separately to retain all saved bank
values through the call, including the primary and navigation roots. -/
def sweepBank (B : ℕ) : Routine (Cabinet.R B) 12 :=
  RegisterMap.program (freeCabinet 0) (Fin.castLEEmb (by unfold Cabinet.R; omega))

theorem sweepBank_runs {B : ℕ} (s : Store (Cabinet.R B) 12)
    {frame cab : Rows 12} {row : Fin 12 → Word} {xs : List ℕ} {bank : Fin (8 * B) → Word}
    (pos : 0 < B) (heap : s.heap = cab ∪ frame.insert a row)
    (dis : cab.Disjoint (frame.insert a row)) (ptr : s.reg (rHdr B) = .ptr a)
    (chain : ChainAt cab (row 1) xs bank) (keys : xs.toFinset = cab.keys) (nd : xs.Nodup) :
    ∃ t, (sweepBank B).Runs s t (4 * cab.keys.card + 10) s.size ∧
      t.heap = frame.insert a (Function.update row 1 .nil) ∧
      t.reg (rHdr B) = .ptr a ∧ t.size + 1 ≤ s.size ∧
      ∀ k, t.reg (rBank B k) = s.reg (rBank B k) := by
  let emb := Fin.castLEEmb (show Cabinet.R 0 ≤ Cabinet.R B by unfold Cabinet.R; omega)
  obtain ⟨u, go, hu, pu, sz⟩ :=
    free_first (B := 0) ⟨s.reg ∘ emb, s.heap⟩ heap dis ptr chain keys nd
  obtain ⟨t, run, final, regs, other⟩ := PolyNavAlloc.regMap_emb_runs _ emb s go
  refine ⟨t, run, final.trans hu, (regs (rHdr 0)).trans pu, ?_, ?_⟩
  · change u.size + B = s.size at sz
    have eq : t.size = u.size := congrArg (fun h : Rows 12 => h.keys.card) final
    omega
  · intro k
    apply other
    rintro ⟨i, eq⟩
    have h : i.val = 6 + k.val := congrArg Fin.val eq
    have hi : i.val < 6 := i.isLt
    omega

theorem reset_runs {B : ℕ} (s : Store (Cabinet.R B) 12)
    {frame : Rows 12} {row : Fin 12 → Word} (heap : s.heap = frame.insert a row)
    (fresh : a ∉ frame) (link : Attached frame r a) (ptr : s.reg (rHdr B) = .ptr a)
    (spare : Spare row) :
    ∃ t b, ((resetHeader B).code (rTmp B)).Runs s t 12 s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ EmptyAt t.heap r a b ∧
      ∀ w, b.lookup a = some w →
        w 3 = row 3 ∧ w 5 = row 5 ∧ w 10 = row 10 ∧ w 11 = row 11 := by
  have rd : s.heap.lookup a = some row := by rw [heap, Finmap.lookup_insert]
  obtain ⟨t, reset, ht, _, _, hx, hy, hz, hn, h3, h5, h10, h11⟩ := resetHeader_runs B s ptr rd
  let w := Function.update (Function.update (Function.update
    (Function.update row 0 .nil) 1 .nil) 2 .nil) 4 (.scalar 0)
  have final : t.heap = (∅ : Rows 12).insert a w ∪ frame := by
    rw [ht, heap, Finmap.insert_insert, ← rows_insert_union fresh, Finmap.empty_union]
  have ne : r ≠ a := by
    obtain ⟨_, hr, _⟩ := link
    exact fun eq => fresh (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hr))
  refine ⟨t, _, reset, final, rows_disjoint_insert_left
    (fun _ m => (Finmap.notMem_empty m).elim) fresh, ?_, ?_⟩
  · rw [final]
    exact singleton_attached link ne hx hy hz hn (by simpa [Spare, w] using spare)
  · intro v hv
    rw [Finmap.lookup_insert] at hv
    obtain rfl := Option.some.inj hv
    exact ⟨h3, h5, h10, h11⟩

/-- Last stage of clear, after the navigation, primary and ticket sweeps.
This also handles the lazy cabinet with an empty address list. -/
def releaseCabinet (B : ℕ) : Routine (Cabinet.R B) 12 :=
  .seq (rTmp B) (freeCabinet B) ((resetHeader B).code (rTmp B))

theorem releaseCabinet_runs {B K : ℕ} (s : Store (Cabinet.R B) 12)
    {frame cab : Rows 12} {row : Fin 12 → Word} {xs : List ℕ} {bank : Fin (8 * K) → Word}
    (heap : s.heap = cab ∪ frame.insert a row) (dis : cab.Disjoint (frame.insert a row))
    (fresh : a ∉ frame) (link : Attached frame r a) (ptr : s.reg (rHdr B) = .ptr a)
    (chain : ChainAt cab (row 1) xs bank) (keys : xs.toFinset = cab.keys)
    (nd : xs.Nodup) (spare : Spare row) :
    ∃ t b, (releaseCabinet B).Runs s t (4 * cab.keys.card + 23) s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ EmptyAt t.heap r a b ∧
      ∀ w, b.lookup a = some w →
        w 3 = row 3 ∧ w 5 = row 5 ∧ w 10 = row 10 ∧ w 11 = row 11 := by
  obtain ⟨u, go, hu, pu, _⟩ := free_first s heap dis ptr chain keys nd
  obtain ⟨t, b, reset, ht, sep, empty, keep⟩ :=
    reset_runs u hu fresh link pu (by simpa [Spare] using spare)
  exact ⟨t, b, (Routine.seq_runs (rTmp B) go reset).mono le_rfl (max_le le_rfl go.output_size),
    ht, sep, empty, keep⟩

section Metadata
open PolyPage PolyPageOps

/-- All four data fields beyond the registry projection. -/
def Upper (targets : Finset ℕ) (row : Fin 12 → Word) :=
  ∀ f : Fin 10, 6 ≤ f.val → ChartIndex.Within targets (row (Fin.castAdd 2 f))

private theorem upper_of_fields {T : Finset ℕ} {w : Fin 12 → Word}
    (x : ChartIndex.Within T (w 6)) (y : ChartIndex.Within T (w 7))
    (z : ChartIndex.Within T (w 8)) (last : w 9 = .nil) : Upper T w := by
  intro f hf
  have cases' : f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · exact x
  · exact y
  · exact z
  · change ChartIndex.Within T (w 9); simp [last, ChartIndex.Within]

private theorem key_upper {tickets pg : Rows 12} {i k} {T : Finset ℕ}
    (ok : KeyOwned12 tickets pg i k) :
    ∃ w, pg.lookup i = some w ∧ Upper T w := by
  obtain ⟨w, rd, _, _, _, _, x, y, z, last, _⟩ := ok
  exact ⟨w, rd, upper_of_fields (by simp [x, ChartIndex.Within])
    (by simp [y, ChartIndex.Within]) (by simp [z, ChartIndex.Within]) last⟩

private theorem page_upper {α : Type*} {child : α → ℕ} {tickets pg p root keys}
    {T : Finset ℕ} (tree : PageTree child tickets pg p root keys) (inc : pg.keys ⊆ T) :
    ∀ i ∈ keys, ∃ w, pg.lookup i = some w ∧ Upper T w := by
  induction tree with
  | tip w rd _ _ _ _ _ _ x y z last _ lo hi _ _ _ =>
    intro i mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨w, rd, upper_of_fields (by simp [x, ChartIndex.Within])
        (by simp [y, ChartIndex.Within]) (by simp [z, ChartIndex.Within]) last⟩
    · exact key_upper lo
    · exact key_upper hi
  | fork w rd _ _ _ _ _ _ x y z last _ lo hi left right _ _ _ _ _ il ir =>
    intro i mem
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with (rfl | rfl | rfl | rfl | rfl) | l | r
    · obtain ⟨_, lrd, _⟩ := left
      obtain ⟨_, rrd, _⟩ := right
      refine ⟨w, rd, upper_of_fields ?_ ?_ (by simp [z, ChartIndex.Within]) last⟩
      · rw [x]; intro k eq; cases eq; exact inc (Finmap.mem_of_lookup_eq_some lrd)
      · rw [y]; intro k eq; cases eq; exact inc (Finmap.mem_of_lookup_eq_some rrd)
    · exact key_upper lo
    · exact key_upper hi
    · exact key_upper left
    · exact key_upper right
    · exact il i l
    · exact ir i r

private theorem tree_page_upper {c addr lo hi pg tickets nav ext h t} {T : Finset ℕ}
    (tree : TreeAt12 c addr lo hi pg tickets nav ext h t) (inc : nav.keys ⊆ T) :
    ∀ u ∈ treeNodes h t, ∀ i ∈ (pg u).rows.keys, ∃ w, nav.lookup i = some w ∧ Upper T w := by
  induction h with
  | zero =>
    intro u hu
    simp only [treeNodes, List.mem_singleton] at hu
    subst u
    simp [tree.2.1]
  | succ h ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨_, _, _, page, sub, _⟩ := tree
      have incl : (pg t.1).rows.keys ⊆ T := by
        intro k hk
        obtain ⟨w, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hk)
        exact inc (Finmap.mem_of_lookup_eq_some (sub _ _ rd))
      intro i hi
      obtain ⟨w, rd, ok⟩ := page_upper page.tree incl i (page.keys ▸ hi)
      exact ⟨w, sub _ _ rd, ok⟩
    · obtain ⟨ch, mem, below⟩ := List.mem_flatMap.mp hu
      exact ih (tree.2.2.2.2.2 ch mem).2.2 u below

/-- Only the high fields of tickets and registry records are external
invariants. All page, directory, key, and recursive resident links follow
from NavRep itself. -/
theorem nav_closed10_of_metadata
    {c e addr lo hi low high tk pg point tag tickets nav res lines slot
      root nodes lineHead order lineOrder m} {T : Finset ℕ}
    (hn : NavRep S c e addr lo hi low high tk pg point tag tickets nav
      res lines slot root nodes lineHead order lineOrder m)
    (inc : nav.keys ⊆ T)
    (ticket : ∀ i w, tickets.lookup i = some w → Upper T w)
    (registry : ∀ k ref, ref ∈ c.nodes.live → ∀ w,
      nav.lookup (Registry.Native.loc c k ref) = some w → Upper T w) :
    Closed10 T nav := by
  apply nav_closed10 hn inc
  intro i w rd outside
  have part : i ∈ nav.keys \ fleetKeys res slot := Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, outside⟩
  rw [hn.ownedPartition] at part
  suffices h : ∃ v, nav.lookup i = some v ∧ Upper T v by
    obtain ⟨v, rv, ok⟩ := h
    obtain rfl := Option.some.inj (rv.symm.trans rd)
    exact ok
  rcases Finset.mem_union.mp part with ht | rest
  · obtain ⟨v, rv⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp ht)
    exact ⟨v, hn.ticketsSub _ _ rv, ticket _ _ rv⟩
  simp only [navStructKeys, Finset.mem_union, Finset.mem_biUnion] at rest
  rcases rest with (⟨u, hu, mem⟩ | ⟨l, hl, mem⟩) | ⟨ref, hr, mem⟩
  · have live := List.mem_toFinset.mp hu
    have reg := hn.bkt.regIn none (.head u) ((hn.liveHeads u).mpr live)
    have tree := hn.tree
    cases eq : m.tree.root with
    | empty => simp [eq, rootNodes] at live
    | live h t =>
      rw [eq] at tree live
      obtain ⟨_, _, _, _, _, node, _⟩ := tree.2.node_mem live
      simp only [nodeOwnKeys, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with (rfl | rfl | rfl) | page
      · obtain ⟨v, rv, _, _, _, _, x, y, z, last, _⟩ := node.hdr
        obtain ⟨_, hiRd, _⟩ := node.hiKey
        refine ⟨v, rv, upper_of_fields ?_ (by simp [y, ChartIndex.Within]) ?_ last⟩
        · rw [x]; intro k he; cases he; exact inc (Finmap.mem_of_lookup_eq_some hiRd)
        · rw [z]; intro k he; cases he; exact inc reg
      · exact key_upper node.loKey
      · exact key_upper node.hiKey
      · exact tree_page_upper tree.2 inc u live i page
  · obtain ⟨_, left, right, _⟩ := hn.lineBounds l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact key_upper left
    · exact key_upper right
  · simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨w, rd, registry none ref hr w rd⟩
    · exact ⟨w, rd, registry (some .actual) ref hr w rd⟩
    · exact ⟨w, rd, registry (some .canonical) ref hr w rd⟩
    · exact ⟨w, rd, registry (some .settled) ref hr w rd⟩

end Metadata

/-- The complete resident header certificate. The primary and cabinet can
refer to any body row, including a ticket embedded in the navigation heap.
The header itself is outside that set of possible targets. -/
theorem populated {M : PhysMerger} {dir : Primal.Stores.Directional hp} {mon : Monotone D}
    (s : (Tagged.kernel M.toMergerSpec hp dir mon).Store)
    {c e addr lo hi low high tk pg point tickets nav res lines slot
      root nodes lineHead order lineOrder} {cab prim : Rows 12}
    {row : Fin 12 → Word} {B : ℕ} {bank : Fin (8 * B) → Word} {xs}
    (hn : NavRep S c e addr lo hi low high tk pg point s.data.book.tag tickets nav
      res lines slot root nodes lineHead order lineOrder
      (RecordKeys.Mutable.named s.data.book.tag s.data.data.idx))
    (split : owned = (cab ∪ nav ∪ prim).insert a row)
    (fresh : a ∉ cab ∪ nav ∪ prim) (dis : cab.Disjoint nav)
    (query : row 0 = root) (arena : row 2 = nodes) (hist : row 4 = .scalar s.history)
    (spare : Spare row) (chain : ChainAt cab (row 1) xs bank) (keys : cab.keys = xs.toFinset)
    (saved : ∀ k, ChartIndex.Within (cab ∪ nav ∪ prim).keys (bank k))
    (ticket : ∀ i w, tickets.lookup i = some w → Upper (cab ∪ nav ∪ prim).keys w)
    (registry : ∀ k ref, ref ∈ c.nodes.live → ∀ w,
      nav.lookup (Registry.Native.loc c k ref) = some w → Upper (cab ∪ nav ∪ prim).keys w)
    (primary : Closed10 (cab ∪ nav ∪ prim).keys prim) :
    HeaderSafe owned a ∧
    (∃ w, owned.lookup a = some w ∧ w 4 = .scalar s.history ∧
      (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon).At
        (Barrier.projectN 8 owned) (w 0) s s.live) ∧
    (∀ i w, owned.lookup i = some w →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ k, w (Fin.castAdd 2 f) = .ptr k → k ∈ owned.keys ∧ k ≠ a) := by
  have an : a ∉ nav := fun ha =>
    fresh (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ha))))
  have sub := subheap_parts split an dis
  have rd : owned.lookup a = some row := by rw [split, Finmap.lookup_insert]
  have inc : nav.keys ⊆ (cab ∪ nav ∪ prim).keys := by
    rw [Finmap.keys_union, Finmap.keys_union]
    exact fun _ hmem => Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
  obtain ⟨head, cabinet⟩ := cabinet_closed chain keys (by
    rw [Finmap.keys_union, Finmap.keys_union]
    exact fun _ hmem => Finset.mem_union_left _ (Finset.mem_union_left _ hmem)) saved
  have closed := nav_closed10_of_metadata hn inc ticket registry
  refine ⟨headerSafe_of_navRep hn sub rd query chain arena,
    ⟨row, rd, hist, by rw [query]; exact round_at s hn sub⟩,
    closed_ptrs_union split fresh (closed10_union (closed10_union cabinet closed) primary)
      hist spare ?_ head ?_⟩
  · obtain ⟨A, inside, within, _⟩ := hn.closed_root
    rw [Barrier.projectN_keys] at inside
    rw [query]
    exact fun k ptr => inc (inside (within k ptr))
  · rw [arena, hn.nodeArHead]
    intro k ptr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (Arena.front_mem ptr.symm)
    have live := hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu
    have resident : addr u ∈ res := by rw [hn.resEq]; exact Finset.mem_image_of_mem _ live
    obtain ⟨_, _, ⟨_, read, _⟩, _⟩ := S.header_mem (hn.bkt.fleet.slots _ resident)
    exact inc (Finmap.mem_of_lookup_eq_some read)

end DCH.Unified.Bootstrap.FunctorQuery
