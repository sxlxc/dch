module

public import DCH.Unified.Bootstrap.Functor.Seed
public import DCH.Unified.Bootstrap.Functor.Lifecycle
import Mathlib.Tactic

/-! Initialize an epoch in the existing bridge header. The exponent and the
four derived integer parameters are supplied in the top five bank slots. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

def initMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Fin 8 ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs TicketRegs; omega)
    (fun i => if i = 1 then some 4 else if i = 2 then some 5
      else if i = 3 then some 6 else none)
    (by intro i k v hi hk; split_ifs at hi hk <;> simp only [Option.some.injEq] at hi hk <;> omega)

private theorem initMap_out (k : Fin 16) (outside : k.val < 4 ∨ 6 < k.val) :
    saved J S k ∉ Set.range (initMap J S) := by
  rintro ⟨i, eq⟩
  have h := congrArg Fin.val eq
  simp only [initMap, route, Function.Embedding.coeFn_mk] at h
  split_ifs at h <;> simp [saved, low, rBank, Cabinet.R] at h <;> omega

private theorem initMap_low (i : Fin 6) :
    low J S ⟨i.val, by unfold Cabinet.R; omega⟩ ∉ Set.range (initMap J S) := by
  rintro ⟨k, eq⟩
  have h := congrArg Fin.val eq
  simp only [initMap, route, Function.Embedding.coeFn_mk] at h
  split_ifs at h <;> simp [saved, low, rBank, Cabinet.R] at h <;> omega

def initialBank (j : ℕ) (k : Fin 16) : Word :=
  match k.val with
  | 11 => .scalar j
  | 12 => .scalar ((2 ^ (j + 1) : ℕ) : ℝ)
  | 13 => .scalar (degree j)
  | 14 => .scalar (rankBudget j)
  | 15 => .scalar (rankCapacity j)
  | _ => .nil

open Merger.Physical.BridgeCode

def initArg (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Script (Regs J S) 12 :=
  assign (.copy (saved J S 15) (initMap J S 0))

def seedCode (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) ((initArg J S).code (guard J S))
    (RegisterMap.program primaryInit12 (initMap J S))

def epochInit12 (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (seedCode J S)
    (RegisterMap.program (spill 2) (low J S))

theorem seed_runs (cp : ℕ) (big : 256 ≤ j) (s : Mem J S)
    (args : ∀ k, s.reg (saved J S k) = initialBank j k) :
    ∃ v, ∃ x : Image S j,
      (seedCode J S).Runs s v
        (21 * rankCapacity j + 38) (s.size + rankCapacity j + 1) ∧
      v.heap = x.data ∪ s.heap ∧ x.data.Disjoint s.heap ∧
      Valid J cp (initial M hp j) x (seedBalance M S cp j) ∧
      x.nav.root = .nil ∧ x.nav.nodes = .nil ∧
      (∀ k, v.reg (saved J S k) = x.bank k) ∧
      ∀ i : Fin 6, v.reg (low J S ⟨i.val, by unfold Cabinet.R; omega⟩) =
        s.reg (low J S ⟨i.val, by unfold Cabinet.R; omega⟩) := by
  let y := s.put (initMap J S 0) (s.reg (saved J S 15))
  have ev : (initArg J S).exec s = some y := rfl
  have arg : y.reg (initMap J S 0) = .scalar (rankCapacity j) := by
    simp [y, Store.put, args, initialBank]
  have keep (i) (h : i ∉ Set.range (initMap J S)) : y.reg i = s.reg i :=
    Function.update_of_ne (fun e => h ⟨0, e.symm⟩) ..
  obtain ⟨p, a, l, run, heap, dis, card, rep, ranks, pts, clean, shape, tidy, cl, anc, last, endPtr⟩ :=
    initPrimary J j big (RegisterMap.gather (initMap J S) y) arg
  obtain ⟨v, go, out, inside, outside⟩ := PolyNavAlloc.regMap_emb_runs _ (initMap J S) y run
  have ok := seed_valid S cp rep card ranks pts clean shape tidy cl (endPtr.symm.trans last)
  have whole := Routine.seq_runs (guard J S) ((initArg J S).sound (guard J S) ev).1 go
  refine ⟨v, seedImage S a l, whole.mono (by change 1 + 1 + _ ≤ _; omega)
    (max_le (by omega) le_rfl), by rw [seed_data]; exact out.trans heap,
    by rw [seed_data]; exact dis, ok, rfl, rfl, ?_, fun i => (outside _ (initMap_low i)).trans (keep _ (initMap_low i))⟩
  intro k
  by_cases h : k.val < 4 ∨ 6 < k.val
  · rw [outside _ (initMap_out k h), keep _ (initMap_out k h), args]
    fin_cases k <;> first | rfl | contradiction
  · have split : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases split with rfl | rfl | rfl
    · exact (inside 1).trans rep.root
    · exact (inside 2).trans anc
    · exact (inside 3).trans (endPtr.trans (congrArg (Arena.front l.buckets.reverse) rep.root))

theorem epochInit12_runs (cp : ℕ) (big : 256 ≤ j) (s : Mem J S)
    {r a : ℕ} {owned frame : Rows 12} (heap : s.heap = owned ∪ frame)
    (sep : owned.Disjoint frame) (empty : EmptyAt s.heap r a owned)
    (hdr : s.reg (header J S) = .ptr a)
    (args : ∀ k, s.reg (saved J S k) = initialBank j k) :
    ∃ t b, (epochInit12 J S).Runs s t (21 * rankCapacity j + 107) (s.size + rankCapacity j + 3) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Active J S cp (initial M hp j) 0 (seedBalance M S cp j) t.heap r a b ∧
      Preserved a owned b ∧
      t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2)) ∧
      t.reg (low J S (rX 2)) = s.reg (low J S (rX 2)) ∧
      t.reg (low J S (rY 2)) = s.reg (low J S (rY 2)) := by
  obtain ⟨v, y, first, out, dis, valid, root, nodes, bank, keep⟩ := seed_runs cp big s args
  obtain ⟨⟨rr, rd, one, two⟩, _, row, _, eq, miss, hist, spare, rfl, nil₀, nil₁, nil₂⟩ := empty
  have rf : frame.lookup r = some rr := by
    rwa [heap, Finmap.lookup_union_right (mt Finmap.mem_keys.mpr miss)] at rd
  have fresh : a ∉ frame := sep a (by rw [eq]; exact Finmap.mem_insert.mpr (.inl rfl))
  rw [eq, ← rows_insert_union fresh, Finmap.empty_union] at heap
  rw [heap] at dis out
  have dy : a ∉ y.data := fun m => dis a m (Finmap.mem_insert.mpr (.inl rfl))
  have read : v.heap.lookup a = some row := by
    rw [out, Finmap.lookup_union_right dy, Finmap.lookup_insert]
  have addr : v.reg (header J S) = .ptr a := (keep 3).trans hdr
  obtain ⟨z, ids, cab, w, run, nd, _, _, hz, dc, keys, chain, _, _, lowKeep⟩ :=
    spill_runs_nil 2 (RegisterMap.gather (low J S) v) (by decide) addr read nil₁
  obtain ⟨t, go, ht, inside, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) v run
  change cab.Disjoint v.heap at dc
  change z.heap = cab ∪ v.heap.insert a _ at hz
  change ChainAt (B := 2) z.heap w ids (fun k => v.reg (saved J S k)) at chain
  rw [funext bank] at chain
  have chain' : ChainAt cab w ids y.bank := by
    apply chain.mono
    intro i hi
    rw [hz, Finmap.lookup_union_left (Finmap.mem_keys.mp (keys ▸ List.mem_toFinset.mpr hi))]
  rw [out, rows_disjoint_union_right] at dc
  have ac : a ∉ cab := fun m => dc.2 a m (Finmap.mem_insert.mpr (.inl rfl))
  have cf : cab.Disjoint frame := fun i m k => dc.2 i m (Finmap.mem_insert.mpr (.inr k))
  have yf : y.data.Disjoint frame := fun i m k => dis i m (Finmap.mem_insert.mpr (.inr k))
  have bf := rows_disjoint_union_left.mpr ⟨cf, yf⟩
  have free : a ∉ cab ∪ y.data := fun m => (Finmap.mem_union.mp m).elim ac dy
  let b := (cab ∪ y.data).insert a (Function.update row 1 w)
  have df : b.Disjoint frame := rows_disjoint_insert_left bf fresh
  have final : t.heap = b ∪ frame := by
    rw [ht, hz, out, ← insert_right yf dy, Finmap.insert_insert, insert_right yf dy,
      ← rows_union_assoc, ← insert_right bf free, rows_insert_union fresh]
  have notR : r ∉ b := fun m => df _ m (Finmap.mem_of_lookup_eq_some rf)
  have savedLow (i : Fin 6) (h : i.val < 4) :
      t.reg (low J S ⟨i.val, by unfold Cabinet.R; omega⟩) =
        s.reg (low J S ⟨i.val, by unfold Cabinet.R; omega⟩) :=
    (inside _).trans ((lowKeep _ (by simp [rCur, Fin.ext_iff]; omega)
      (by simp [rTmp, Fin.ext_iff]; omega)).trans (keep i))
  refine ⟨t, b, (Routine.seq_runs (guard J S) first go).mono (by unfold spillTime; omega)
    ?_, final, df, ?_, ?_, savedLow 0 (by decide), savedLow 1 (by decide), savedLow 2 (by decide)⟩
  · have sz := first.output_size
    change max _ (v.size + 2) ≤ _
    omega
  · refine ⟨⟨rr, by rw [final, Finmap.lookup_union_right notR, rf], one, two⟩, _, _, free, rfl,
      mt Finmap.mem_keys.mp notR, by simpa using hist, by simpa [Spare] using spare,
      y, cab, ids, ?_, rfl, by simp [nil₀, root], by simp [nil₂, nodes]⟩
    exact ⟨valid, dc.1, by simpa using chain', keys, nd⟩
  · intro old newRow ho hn
    rw [eq, Finmap.lookup_insert] at ho
    unfold b at hn; rw [Finmap.lookup_insert] at hn
    obtain rfl := Option.some.inj ho
    obtain rfl := Option.some.inj hn
    simp

end DCH.Unified.Bootstrap.Functor
