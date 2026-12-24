module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Spine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- A nonempty sibling forest includes at least one full subtree and one separator. -/
theorem forest_size {h : ℕ} (cs : List (NTree h)) (its : List Item)
    (len : cs.length = its.length) (non : cs ≠ []) :
    2 ^ (h+1) ≤ (its ++ (cs.map NTree.inOrder).flatten).length := by
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil non
  have := c.inOrder_length_ge
  simp only [List.length_append, List.map_cons, List.flatten_cons, List.length_cons] at len ⊢
  omega

theorem outside_size {h H : ℕ} (ctx : NPath h H) :
    (ctx.leftLevel h ≠ [] → 2 ^ (h+1) ≤ ctx.leftInOrder.length) ∧
    (ctx.rightLevel h ≠ [] → 2 ^ (h+1) ≤ ctx.rightInOrder.length) := by
  induction ctx with
  | top => simp [NPath.leftLevel, NPath.rightLevel]
  | @up h H addr li ri lc rc nl nr lo hi out ih =>
    have upper {d : ℕ} (p : NPath (d+1) H) :
        (p.leftLevel (d+1) = [] → p.leftLevel d = []) ∧
        (p.rightLevel (d+1) = [] → p.rightLevel d = []) := by
      suffices ∀ {k T : ℕ} (o : NPath k T), d+1 ≤ k →
          (o.leftLevel (d+1) = [] → o.leftLevel d = []) ∧
          (o.rightLevel (d+1) = [] → o.rightLevel d = []) from this p le_rfl
      intro k T o
      induction o with
      | top => simp [NPath.leftLevel,NPath.rightLevel]
      | @up k _ _ _ _ _ _ _ _ _ _ o step =>
        intro hk
        obtain ⟨l,r⟩ := step (by omega)
        simp only [NPath.leftLevel,NPath.rightLevel,List.append_eq_nil_iff,List.flatMap_eq_nil_iff]
        exact ⟨fun ⟨hl,emp⟩ => ⟨l hl, fun c hc => (c.levelAt_nonempty hk (emp c hc)).elim⟩,
          fun ⟨emp,hr⟩ => ⟨fun c hc => (c.levelAt_nonempty hk (emp c hc)).elim,r hr⟩⟩
    have pow : 2 ^ (h+1) ≤ 2 ^ (h+1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · intro hne
      rw [NPath.leftInOrder, List.length_append]
      by_cases emp : lc = []
      · have ext : out.leftLevel (h+1) ≠ [] := by
          intro z; apply hne
          simp [NPath.leftLevel,emp,(upper out).1 z]
        exact (pow.trans (ih.1 ext)).trans (Nat.le_add_right ..)
      · rw [(interleavePrefix_perm _ _ (by simp [nl] :
            (lc.map NTree.inOrder).length = li.length)).length_eq]
        exact (forest_size lc li nl emp).trans (Nat.le_add_left ..)
    · intro hne
      rw [NPath.rightInOrder, List.length_append]
      by_cases emp : rc = []
      · have ext : out.rightLevel (h+1) ≠ [] := by
          intro z; apply hne
          simp [NPath.rightLevel,emp,(upper out).2 z]
        exact (pow.trans (ih.2 ext)).trans (Nat.le_add_left ..)
      · rw [(interleaveSuffix_perm _ _ (by simp [nr] :
            (rc.map NTree.inOrder).length = ri.length)).length_eq]
        exact (forest_size rc ri nr emp).trans (Nat.le_add_right ..)

variable {h H : ℕ} {t : NTree H} {m : Item} {pre suf : List Item}

theorem pivot_bounds {u : NTree h} {ctx : NPath h H}
    (plug : ctx.plug u = t) (hm : m ∈ u.inOrder)
    (ord : t.inOrder = pre ++ m :: suf) (nd : t.allAddrs.Nodup) :
    ctx.leftInOrder.length ≤ pre.length ∧ ctx.rightInOrder.length ≤ suf.length := by
  obtain ⟨ls,rs,e⟩ := List.append_of_mem hm
  have eq : pre ++ [m] ++ suf = (ctx.leftInOrder ++ ls) ++ [m] ++ (rs ++ ctx.rightInOrder) := by
    have ord' := ctx.plug_inOrder u
    rw [plug,ord,e] at ord'
    simpa [List.append_assoc] using ord'
  have n := List.Nodup.of_map Item.addr (List.nodup_append.mp nd).1
  rw [ord] at n
  obtain ⟨l,r⟩ := nodup_append_mid_inj (by simpa using n) eq
  rw [l,r,List.length_append,List.length_append]; omega

/-- Interior levels already contain an exponential number of items on each side. -/
theorem interior_bound {u : NTree h} {ctx : NPath h H}
    (plug : ctx.plug u = t) (hm : m ∈ u.inOrder)
    (ord : t.inOrder = pre ++ m :: suf) (nd : t.allAddrs.Nodup)
    (left : ctx.leftLevel h ≠ []) (right : ctx.rightLevel h ≠ []) :
    h+1 ≤ Nat.log 2 (min pre.length suf.length + 1) := by
  obtain ⟨l,r⟩ := pivot_bounds plug hm ord nd
  obtain ⟨a,b⟩ := outside_size ctx
  apply Nat.le_log_of_pow_le (by decide)
  exact (le_min ((a left).trans l) ((b right).trans r)).trans (Nat.le_succ _)

/-- The host of an internal pivot has two full adjacent children. -/
theorem host_bound {d : ℕ} {u : NTree (d+1)} {ctx : NPath (d+1) H}
    {li ri : List Item} {lc rc : List (NTree d)} {x y : NTree d}
    (plug : ctx.plug u = t) (its : u.items = li ++ [m] ++ ri)
    (cs : u.children = lc ++ [x,y] ++ rc)
    (nl : lc.length = li.length) (nr : rc.length = ri.length)
    (ord : t.inOrder = pre ++ m :: suf) (nd : t.allAddrs.Nodup) :
    d + 1 ≤ Nat.log 2 (min pre.length suf.length + 1) := by
  let left := interleavePrefix (lc.map NTree.inOrder) li
  let right := interleaveSuffix ri (rc.map NTree.inOrder)
  have sub : u.inOrder = left ++ x.inOrder ++ [m] ++ (y.inOrder ++ right) := by
    have eq := interleave_split (lc.map NTree.inOrder) li x.inOrder (m :: ri)
      (y.inOrder :: rc.map NTree.inOrder) (by simp [nl]) (by simp [nr])
    rw [NTree.inOrder, cs, its]
    simpa only [left, right, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      interleaveSuffix] using eq
  have full := ctx.plug_inOrder u
  rw [plug,ord,sub] at full
  have eq : pre ++ [m] ++ suf = (ctx.leftInOrder ++ left ++ x.inOrder) ++ [m] ++
      (y.inOrder ++ right ++ ctx.rightInOrder) := by simpa [List.append_assoc] using full
  have n := List.Nodup.of_map Item.addr (List.nodup_append.mp nd).1
  rw [ord] at n
  obtain ⟨l,r⟩ := nodup_append_mid_inj (by simpa using n) eq
  apply Nat.le_log_of_pow_le (by decide)
  rw [l,r]
  simp only [List.length_append]
  have := x.inOrder_length_ge
  have := y.inOrder_length_ge
  omega
