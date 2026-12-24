module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def C_pot_join := K_del * K_split
def C_join := K_split * popCost + K_del * finishCost 0 + 12

def joinLog (x y : ℕ) := Nat.log 2 (min x y + 1)

theorem combined_cost {p q z p' k w n d : ℕ}
    (pop : k + K_del * p' ≤ K_del * p + popCost)
    (finish : w + K_split * z ≤ K_split * (p' + q) + finishCost n)
    (le : n ≤ d) :
    k + w + 10 + C_pot_join * z ≤ C_pot_join * (p+q) + C_join * (1+d) := by
  have dom : finishCost n ≤ finishCost 0 * (1+d) := by
    unfold finishCost carryCost climbCost
    rw [show 0 + 1 = 1 by rfl, Nat.mul_one]
    have u := Nat.mul_le_mul_left (climbStep.cost + 2) (show n+1 ≤ 1+d by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
    omega
  have hk : k ≤ K_split * k := Nat.le_mul_of_pos_left _ (by unfold K_split; omega)
  have hw : w ≤ K_del * w := Nat.le_mul_of_pos_left _ (by unfold K_del; omega)
  have h1 := Nat.mul_le_mul_left K_split pop
  have h2 := Nat.mul_le_mul_left K_del (finish.trans (Nat.add_le_add_left dom _))
  unfold C_pot_join C_join
  nlinarith [Nat.zero_le (K_split * popCost * d)]

def joinBoth : Prog24 :=
  Routine.seq rGuard ((Step.read rItem prevField reg21).toRoutine rGuard)
    (Routine.seq rGuard popRoutine finishRoutine)

theorem joinBoth_runs {s : Store24} {a b f : Rows} {xs ys : List Item}
    {p q l r : ℕ} {m : Item}
    (left : Tree24Model l (xs ++ [m]) p a) (right : Tree24Model r ys q b)
    (hh : s.heap = a ∪ (b ∪ f)) (da : a.Disjoint (b ∪ f)) (db : b.Disjoint f)
    (gl : s.reg rRoot = .ptr l) (gm : s.reg rItem = .ptr m.addr) (gr : s.reg rKey = .ptr r)
    (gy : s.reg rPay = optPtr (ys.map Item.addr).head?)
    (sort : List.Pairwise (· < ·) (((xs ++ [m]) ++ ys).map Item.key)) :
    ∃ t z root' phi work,
      joinBoth.Runs s t work (max s.size (t.size + 1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ t.reg rRoot = .ptr root' ∧
      Tree24Model root' (xs ++ [m] ++ ys) phi z ∧
      work + 4 + C_pot_join * phi ≤ C_pot_join * (p + q) +
        C_join * (1 + joinLog (xs ++ [m]).length ys.length) := by
  have dll : DLLAt a ((xs.map Item.addr) ++ [m.addr]) := by
    obtain ⟨_, _, _, order, _, _, _, _, dl, _⟩ := left
    simpa [order] using dl
  let ads := xs.map Item.addr
  have idx : ads.length < (ads ++ [m.addr]).length := by simp
  obtain ⟨row, lookup, prev, _⟩ := dll _ idx
  have get : (ads ++ [m.addr])[ads.length]'idx = m.addr := by simp
  rw [get] at lookup
  have rowPrev (ne : xs ≠ []) : row prevField = optPtr ads.getLast? := by
    have pos : 0 < ads.length := by simp [ads, List.length_pos_iff, ne]
    rw [prev, List.getElem?_append_left (by omega : ads.length - 1 < ads.length),
      List.getLast?_eq_getElem?]
  have look : s.heap.lookup m.addr = some row := by rw [hh]; exact lookup_union_owned lookup
  let u := s.put reg21 (row prevField)
  have read := Step.exec_read rItem prevField reg21 (s := s) gm look
  have run := ((Step.read rItem prevField reg21).sound rGuard read).1
  have keep (i : Fin R) (ne : i ≠ reg21) : u.reg i = s.reg i := Function.update_of_ne ne _ _
  obtain ⟨v, a', c, host, p', k, pop, sz, saved, gn, hv, da', dc, kc, ic, model, cost⟩ :=
    popRoutine_runs (s := u) left hh da ((keep _ (by decide)).trans gl) ((keep _ (by decide)).trans gm)
  have gx (ne : xs ≠ []) : v.reg reg21 = optPtr (xs.map Item.addr).getLast? := by
    rw [saved.prev]; dsimp only [u, Store.put]; rw [Function.update_self]; exact rowPrev ne
  have eq : xs ++ [m] ++ ys = xs ++ m :: ys := by simp
  obtain ⟨t, z, rt, phi, w, tail, ht, dz, reg, hm, hw⟩ :=
    finishRoutine_runs model right kc ic hv da' dc db
      (saved.item.trans ((keep _ (by decide)).trans gm))
      (saved.key.trans ((keep _ (by decide)).trans gr))
      (saved.pay.trans ((keep _ (by decide)).trans gy)) gn gx (by rwa [← eq])
  have full := Routine.seq_runs rGuard run (Routine.seq_runs rGuard pop tail)
  rw [← eq] at hm
  refine ⟨t, z, rt, phi, _, full.mono le_rfl ?_, ht, dz, reg, hm, ?_⟩
  · change v.size ≤ s.size at sz
    change max (s.size + 0) (max s.size (max v.size (t.size + 1))) ≤ _
    omega
  · have le : Nat.log 2 (min xs.length ys.length + 1) ≤ joinLog (xs ++ [m]).length ys.length :=
      Nat.log_mono_right (by simp)
    have h := combined_cost cost hw le
    change 1 + 1 + (k + 1 + w) + 4 + _ ≤ _
    omega

/-- Join uses rRoot and rKey for the input roots (nil for empty trees),
rItem for the last left item and rPay for the first right item. It returns the root in rRoot. -/
def joinRoutine : Prog24 :=
  Routine.seq rGuard ((Step.clear rNull).toRoutine rGuard)
    (choose rRoot ((Step.copy rKey rRoot).toRoutine rGuard)
      (choose rKey (Routine.skip R 10) joinBoth))

theorem join_sorted {xs ys : List Item} {l r p q a b}
    (hl : Tree24Model l xs p a) (hr : Tree24Model r ys q b)
    (lt : ∀ x ∈ xs, ∀ y ∈ ys, x.key < y.key) :
    List.Pairwise (· < ·) ((xs ++ ys).map Item.key) := by
  obtain ⟨_, _, _, _, _, sl, _⟩ := hl
  obtain ⟨_, _, _, _, _, sr, _⟩ := hr
  rw [List.map_append, List.pairwise_append]
  refine ⟨sl, sr, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  exact lt u hu v hv

theorem join_min_cost (x y : ℕ) : 4 ≤ C_join * (1 + joinLog x y) := by
  have h : 4 ≤ C_join := by unfold C_join; omega
  exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Joining preserves every item record address, including the promoted separator.
The peak is at most the larger of the initial size and the final size plus one. -/
theorem joinRoutine_runs {s : Store24} {a b f : Rows} {xs ys : List Item} {p q : ℕ}
    (left : Model (s.reg rRoot) xs p a) (right : Model (s.reg rKey) ys q b)
    (hh : s.heap = a ∪ b ∪ f) (dab : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (gm : s.reg rItem = optPtr (xs.map Item.addr).getLast?)
    (gy : s.reg rPay = optPtr (ys.map Item.addr).head?)
    (lt : ∀ x ∈ xs, ∀ y ∈ ys, x.key < y.key) :
    ∃ t z phi work,
      joinRoutine.Runs s t work (max s.size (t.size + 1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg rRoot) (xs ++ ys) phi z ∧
      work + C_pot_join * phi ≤ C_pot_join * (p + q) +
        C_join * (1 + Nat.log 2 (min xs.length ys.length + 1)) ∧
      t.size ≤ f.keys.card + 2 * (xs.length + ys.length) ∧
      max s.size (t.size + 1) ≤ f.keys.card + 2 * (xs.length + ys.length) + 1 := by
  have bound : s.size ≤ f.keys.card + 2 * (xs.length + ys.length) := by
    rw [Store.size, hh, rows_union_card df, rows_union_card dab]
    have := left.card_le
    have := right.card_le
    omega
  let u := s.put rNull .nil
  have run : ((Step.clear rNull).toRoutine rGuard).Runs s u 1 s.size := by
    exact ((Step.clear rNull).sound rGuard (Step.exec_clear _ s)).1
  have keep (i : Fin R) (ne : i ≠ rNull) : u.reg i = s.reg i := Function.update_of_ne ne _ _
  have gn : u.reg rNull = .nil := by dsimp only [u, Store.put]; rw [Function.update_self]
  have small := join_min_cost xs.length ys.length
  unfold joinLog at small
  rcases left with ⟨hr, rfl, rfl, rfl⟩ | ⟨l, gl, hl⟩
  · let t := u.put rRoot (u.reg rKey)
    have cp : ((Step.copy rKey rRoot).toRoutine rGuard).Runs u t 1 u.size :=
      ((Step.copy rKey rRoot).sound rGuard (Step.exec_copy _ _ u)).1
    have test : u.reg rRoot = u.reg rNull := by rw [keep _ (by decide), hr, gn]
    have br := choose_yes (choose rKey (Routine.skip R 10) joinBoth) test cp
    have full := Routine.seq_runs rGuard run br
    rw [Finmap.empty_union] at hh df
    have rt : t.reg rRoot = s.reg rKey := by
      dsimp only [t, Store.put]; rw [Function.update_self, keep _ (by decide)]
    have st : t.size = s.size := rfl
    have su : u.size = s.size := rfl
    refine ⟨t, b, q, _, full.mono le_rfl (by omega), hh, df, by rw [rt]; exact right, ?_, by omega, by omega⟩
    rw [Nat.zero_add]; omega
  have gL : u.reg rRoot = .ptr l := (keep _ (by decide)).trans gl
  have ne : u.reg rRoot ≠ u.reg rNull := by rw [gL, gn]; simp
  rcases right with ⟨hr, rfl, rfl, rfl⟩ | ⟨r, gr, hR⟩
  · have test : u.reg rKey = u.reg rNull := by rw [keep _ (by decide), hr, gn]
    have br := choose_no ((Step.copy rKey rRoot).toRoutine rGuard) ne
      (choose_yes joinBoth test (Routine.skip_runs u))
    have full := Routine.seq_runs rGuard run br
    rw [Finmap.union_empty] at hh df
    have sz : u.size = s.size := rfl
    refine ⟨u, a, p, _, full.mono le_rfl (by omega), hh, df,
      .inr ⟨l, gL, by simpa using hl⟩, ?_, by omega, by omega⟩
    simp only [Nat.add_zero]; omega
  · obtain ⟨pre, m, rfl⟩ : ∃ pre m, xs = pre ++ [m] :=
      ⟨_, _, (List.dropLast_append_getLast hl.nonempty).symm⟩
    have gR : u.reg rKey = .ptr r := (keep _ (by decide)).trans gr
    have ne' : u.reg rKey ≠ u.reg rNull := by rw [gR, gn]; simp
    have mid : u.reg rItem = .ptr m.addr := by
      rw [keep _ (by decide), gm]; simp [optPtr]
    obtain ⟨daf, dbf⟩ := (Finmap.disjoint_union_left ..).mp df
    rw [Finmap.union_assoc] at hh
    obtain ⟨t, z, rt, phi, k, both, ht, dz, reg, model, hw⟩ :=
      joinBoth_runs (s := u) hl hR hh ((Finmap.disjoint_union_right ..).mpr ⟨dab, daf⟩)
        dbf gL mid gR ((keep _ (by decide)).trans gy) (join_sorted hl hR lt)
    have br := choose_no ((Step.copy rKey rRoot).toRoutine rGuard) ne
      (choose_no (Routine.skip R 10) ne' both)
    have full := Routine.seq_runs rGuard run br
    have su : u.size = s.size := rfl
    have size : t.size ≤ f.keys.card + 2 * ((pre ++ [m]).length + ys.length) := by
      rw [Store.size, ht, rows_union_card dz]
      have le := model.card_le
      rw [List.length_append] at le
      omega
    refine ⟨t, z, phi, _, full.mono le_rfl (by omega), ht, dz, .inr ⟨rt, reg, model⟩,
      ?_, size, by omega⟩
    unfold joinLog at hw
    omega
