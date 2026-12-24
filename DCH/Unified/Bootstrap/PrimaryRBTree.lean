module

public import DCH.Unified.Bootstrap.PrimaryTicket
public import DCH.Columns.TreeErase
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Part 3a-1 of the polymorphic 12-field primary catalog: widened 4 → 12
red-black tree operations (`rbInsert12`, `rbDelete12` via `Barrier.widen_framed 8`)
with exact leak-free heap partitioning, read-only lower-bound search
(`rbLowerBound12`), and zero-allocation right-rotation hardware-`.release`
reclamation (`freeRBTree12`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryRBTree
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open DCH.Columns.TreeMachine RBTree RBNode RBColor
open DCH.Unified.Bootstrap.PrimaryTicket
open FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Exact 4-Field & 12-Field Helpers -/

section Helpers

/-- Every pointer in fields `0..3` of `h` targets an address in `S`. -/
def Closed4 (S : Finset ℕ) (h : Rows 12) : Prop :=
  ∀ i row, h.lookup i = some row →
    ∀ f : Fin 4, ∀ a, row (Fin.castAdd 8 f) = .ptr a → a ∈ S

/-- Extra fields `4..11` of every row in `h` are `.nil`. -/
def ExtraNil4 (h : Rows 12) : Prop :=
  ∀ i row, h.lookup i = some row → ∀ j : Fin 8, row (Fin.natAdd 4 j) = .nil

/-- Restrict a row finmap to keys in `S`. -/
def restrictRows {F : ℕ} (h : Rows F) (S : Finset ℕ) : Rows F :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨h.keys ∩ S, fun i => if i ∈ S then h.lookup i else none⟩,
      fun i => by
        by_cases hi : i ∈ S <;> simp [hi, Finmap.lookup_isSome, Finmap.mem_keys]⟩

@[simp] theorem restrictRows_keys {F : ℕ} (h : Rows F) (S : Finset ℕ) :
    (restrictRows h S).keys = h.keys ∩ S := by
  simp [restrictRows]

@[simp] theorem restrictRows_lookup {F : ℕ} (h : Rows F) (S : Finset ℕ) (i : ℕ) :
    (restrictRows h S).lookup i = if i ∈ S then h.lookup i else none := by
  simp [restrictRows]

theorem restrictRows_partition {F : ℕ} {h rest : Rows F} {S : Finset ℕ}
    (hSsub : S ⊆ h.keys)
    (hdis : Disjoint S rest.keys)
    (hrest : ∀ i ∉ S, h.lookup i = rest.lookup i) :
    h = restrictRows h S ∪ rest ∧ (restrictRows h S).Disjoint rest ∧
      (restrictRows h S).keys = S := by
  have hkeys : (restrictRows h S).keys = S := by
    rw [restrictRows_keys, Finset.inter_eq_right.mpr hSsub]
  have hdis' : (restrictRows h S).Disjoint rest := by
    intro i hi1 hi2
    have h1 : i ∈ S := hkeys ▸ Finmap.mem_keys.mpr hi1
    exact Finset.disjoint_left.mp hdis h1 (Finmap.mem_keys.mpr hi2)
  refine ⟨?_, hdis', hkeys⟩
  apply Finmap.ext_lookup; intro i
  by_cases hi : i ∈ S
  · have hmem : i ∈ restrictRows h S := Finmap.mem_keys.mp (hkeys.symm ▸ hi)
    rw [Finmap.lookup_union_left hmem, restrictRows_lookup, ite_eq_left hi]
  · have hnm : i ∉ restrictRows h S := fun m => hi (hkeys ▸ Finmap.mem_keys.mpr m)
    rw [Finmap.lookup_union_right hnm, hrest i hi]

theorem names_card_eq_size {t : Tree} (hsep : Separate t) : (names t).card = t.size := by
  induction t with
  | nil => simp [names, RBNode.size]
  | node c l v r il ir =>
    obtain ⟨hl, hr, hdis, sl, sr⟩ := hsep
    simp only [names, RBNode.size]
    rw [Finset.card_insert_of_notMem (by simp [hl, hr]),
        Finset.card_union_of_disjoint hdis, il sl, ir sr]

theorem contents_size (read : Word → α) (t : Tree) : (contents read t).size = t.size := by
  induction t with
  | nil => rfl
  | node _ l _ r il ir =>
    change (contents read l).size + (contents read r).size + 1 = l.size + r.size + 1
    rw [il, ir]

theorem contents_depth (read : Word → α) (t : Tree) : (contents read t).depth = t.depth := by
  induction t with
  | nil => rfl
  | node _ l _ r il ir =>
    change max (contents read l).depth (contents read r).depth + 1 = max l.depth r.depth + 1
    rw [il, ir]

theorem rb_depth_bound {t : Tree} {cmp : Word → Word → Ordering}
    (hwf : (contents id t).WF cmp) : t.depth ≤ 2 * (t.size + 1).log2 := by
  have hd := hwf.depth_bound
  rwa [contents_depth, contents_size] at hd

theorem stored_closed4 {h : Rows 12} {t : Tree} {ids : Finset ℕ}
    (hkeys : h.keys = names t) (hst : Stored (Barrier.projectN 8 h) t)
    (href : References ids t) :
    Closed4 (h.keys ∪ ids) h := by
  have aux : ∀ {u : Tree}, Stored (Barrier.projectN 8 h) u → References ids u →
      names u ⊆ names t →
      ∀ i row, h.lookup i = some row → i ∈ names u →
        ∀ f : Fin 4, ∀ a, row (Fin.castAdd 8 f) = .ptr a → a ∈ names t ∪ ids := by
    intro u hsu hru hsub
    induction hsu with
    | nil => intro _ _ _ hi; simp [names] at hi
    | @node c l v r read hl hr il ir =>
      obtain ⟨⟨aid, haid, hvdata⟩, hrl, hrr⟩ := hru
      have hsubL : names l ⊆ names t := fun x hx => hsub (by simp [names, hx])
      have hsubR : names r ⊆ names t := fun x hx => hsub (by simp [names, hx])
      intro i row hlk hi f a hptr
      simp only [names, Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with rfl | hiL | hiR
      · rw [Barrier.projectN_lookup, hlk, Option.map_some] at read
        have hproj : Barrier.projectRow 8 row = record c l v r := Option.some.inj read
        have hval : record c l v r f = .ptr a := by
          have := congrFun hproj f
          simpa [Barrier.projectRow, hptr] using this.symm
        fin_cases f
        · cases c <;> simp [record, IntervalTree.BTree.Addressed.DirectoryMachine.row, colorWord] at hval
        · simp [record, IntervalTree.BTree.Addressed.DirectoryMachine.row, hvdata] at hval
          subst hval; exact Finset.mem_union_right _ haid
        · simp [record, IntervalTree.BTree.Addressed.DirectoryMachine.row] at hval
          cases l with
          | nil => simp [root] at hval
          | node _ _ vl _ =>
            simp [root] at hval; subst hval
            exact Finset.mem_union_left _ (hsubL (by simp [names]))
        · simp [record, IntervalTree.BTree.Addressed.DirectoryMachine.row] at hval
          cases r with
          | nil => simp [root] at hval
          | node _ _ vr _ =>
            simp [root] at hval; subst hval
            exact Finset.mem_union_left _ (hsubR (by simp [names]))
      · exact il hrl hsubL i row hlk hiL f a hptr
      · exact ir hrr hsubR i row hlk hiR f a hptr
  intro i row hlk f a hptr
  have hi : i ∈ names t := hkeys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk)
  rw [hkeys]
  exact aux hst href (Finset.Subset.refl _) i row hlk hi f a hptr

theorem extraNil4_closed10 {S : Finset ℕ} {h : Rows 12}
    (hc4 : Closed4 S h) (hen : ExtraNil4 h) : Closed10 S h := by
  intro i row rd f a hptr
  by_cases hlt : f.val < 4
  · exact hc4 i row rd ⟨f.val, hlt⟩ a hptr
  · have hge : 4 ≤ f.val := Nat.le_of_not_lt hlt
    have hlt8 : f.val - 4 < 8 := by omega
    have hf : Fin.castAdd 2 f = Fin.natAdd 4 ⟨f.val - 4, hlt8⟩ := by ext; simp; omega
    rw [hf, hen i row rd ⟨f.val - 4, hlt8⟩] at hptr
    cases hptr

end Helpers

/-! ### 2. Exact Heap-Key Versions of `TreeMachine.insertion` & `TreeMachine.deletion` -/

section Exact4

private theorem slot_exact (s : Mem) (t : Tree) (fs : List Crumb)
    (frames : Stack s.heap (s.reg 4) fs) (rep : Stored s.heap t) (sep : Separate t)
    (dis : Disjoint (names t) (stackNames fs)) (ptr : s.reg 0 = root t) (null : s.reg 15 = .nil) :
    ∃ u, putSlot.Runs s u 13 (s.size + 1) ∧ SlotPost s u t (w := s.reg 4) fs ∧
      (∀ i ∉ names (placed (newRoot s) t), u.heap.lookup i = s.heap.lookup i) ∧
      (∀ i ∈ names (placed (newRoot s) t), i ∈ names t ∨ i = (newRoot s).addr) := by
  cases t with
  | nil =>
    let z := s.put 1 (.scalar 1)
    let u := MakeRecord.made z 0 leafSources
    let n := MakeRecord.fresh s.heap
    let v := newRoot s
    have prep : (Merger.Physical.BridgeCode.set 1 1 : Code).exec s = some z := rfl
    have make := MakeRecord.make_runs z 0 leafSources (by intro j; fin_cases j <;> decide)
    have test : (Comparison.equal 0 15).target s = some true := by simp [Comparison.target, ptr, null, root]
    have commit := Routine.branch_runs (Q := ((Script.atom (.write 0 1 5) : Code).code 0)) test
      (Routine.seq_runs 0 (((Merger.Physical.BridgeCode.set 1 1 : Code).sound 0 prep).1) make)
    have words : z.reg ∘ leafSources = record red .nil v .nil := by
      funext j; fin_cases j <;> first | rfl | exact null
    have heap : u.heap = s.heap.insert n (record red .nil v .nil) := by
      change s.heap.insert n (z.reg ∘ leafSources) = _; rw [words]
    have keep (i) (hi : i ∈ s.heap.keys) : u.heap.lookup i = s.heap.lookup i :=
      heap ▸ Finmap.lookup_insert_of_ne _ (fun eq => fresh_free _ (eq ▸ hi))
    have size : u.size ≤ s.size + 1 := make.output_size
    refine ⟨u, commit.mono le_rfl (by change max s.size (max s.size (s.size + 1)) ≤ s.size + 1; omega),
      ⟨rfl, frames.mono (fun i hi => keep _ (frames.live hi)), rfl,
       .node (heap ▸ Finmap.lookup_insert _) .nil .nil, by simp [placed, Separate, names],
       by simpa [placed, names, newRoot] using (fun hi => fresh_free _ (frames.live hi) : n ∉ stackNames fs),
       fun j hj => by
         have n0 : j ≠ 0 := by intro e; subst j; contradiction
         have n1 : j ≠ 1 := by intro e; subst j; contradiction
         simp [u, MakeRecord.made, z, Store.put, n0, n1],
       fun i _ => keep i, size⟩, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ n := fun eq => hi (by simp [placed, names, newRoot, n, eq])
      exact heap ▸ Finmap.lookup_insert_of_ne _ hne
    · intro i hi; simp [placed, names] at hi; exact .inr hi
  | node c l v r =>
    obtain ⟨lk, hl, hr⟩ := stored_node (dir := false) |>.mp rep
    let v' : Entry := ⟨v.addr, s.reg 5⟩
    let u : Mem := ⟨s.reg, s.heap.insert v.addr (record c l v' r)⟩
    have write : Function.update (record c l v r) 1 (s.reg 5) = record c l v' r := by
      funext j; fin_cases j <;> rfl
    have exec : (Script.atom (.write 0 1 5) : Code).exec s = some u := by
      change s.heap.lookup v.addr = some (record c l v r) at lk
      simp [Script.exec, Atom.exec, ptr, root, lk, u, write]
    obtain ⟨run, size⟩ := (Script.atom (.write 0 1 5) : Code).sound 0 exec
    have test : (Comparison.equal 0 15).target s = some false := by simp [Comparison.target, ptr, root, null]
    have rest := Routine.branch_runs
      (P := Routine.seq 0 ((Merger.Physical.BridgeCode.set 1 1 : Code).code 0) (MakeRecord.make 0 leafSources)) test run
    have keep (i) (hi : i ≠ v.addr) : u.heap.lookup i = s.heap.lookup i := Finmap.lookup_insert_of_ne _ hi
    have ⟨vl, vr, _, _, _⟩ := sep
    have member : v.addr ∈ names (.node c l v r) := by simp [names]
    refine ⟨u, rest.mono (by decide) (by omega),
      ⟨ptr, frames.mono (fun i hi => keep i (fun eq => Finset.disjoint_left.mp dis member (eq ▸ hi))), rfl,
       .node (Finmap.lookup_insert _) (hl.mono (fun i hi => keep i (fun eq => vl (eq ▸ hi))))
         (hr.mono (fun i hi => keep i (fun eq => vr (eq ▸ hi)))),
       sep, dis, fun _ _ => rfl, fun i hi _ => keep i (fun eq => hi (eq ▸ member)), by omega⟩, ?_, ?_⟩
    · intro i hi; exact keep i (fun eq => hi (by simp [placed, names, eq]))
    · intro i hi; simp only [placed, names] at hi ⊢; exact .inl hi

theorem insertion_runs_exact {key : Word → ℝ} {ids t} (s : Mem)
    {rb4 rest4 : Rows 4} (hheap : s.heap = rb4 ∪ rest4) (hdis : rb4.Disjoint rest4)
    (hrbKeys : rb4.keys = names t)
    (index : Index key ids s.heap t)
    (ptr : s.reg 0 = root t) (new_ : ∃ i ∈ ids, s.reg 5 = .ptr i)
    (input : s.reg 6 = .scalar (key (s.reg 5))) :
    ∃ u p rb4', p.data = s.reg 5 ∧
      DCH.Columns.TreeMachine.insertion.Runs s u (insertionRate * (t.depth + 1)) (s.size + 1) ∧
      u.reg 0 = root (changed t p key) ∧
      u.heap = rb4' ∪ rest4 ∧ rb4'.Disjoint rest4 ∧
      rb4'.keys = names (changed t p key) ∧
      Stored rb4' (changed t p key) ∧
      Separate (changed t p key) ∧
      References ids (changed t p key) ∧
      Disjoint ids (names (changed t p key)) ∧
      (∀ i ∈ names (changed t p key), i ∈ names t ∨ i ∉ s.heap.keys) := by
  let initial := initialized s t
  let z := locate key (key (s.reg 5)) t []
  obtain ⟨m, down, search⟩ := descent_runs initial t [] (key (s.reg 5)) key ids
    index.table index.references index.disjoint index.stored index.separate
    (by simp [stackNames]) .nil ptr input rfl rfl
  let p := newRoot m
  have pdata : p.data = s.reg 5 := search.saved 5 (by decide) (by decide) (by decide)
  have null : m.reg 15 = .nil := search.saved 15 (by decide) (by decide) (by decide)
  obtain ⟨b, put_, publish, hbOut, hbIn⟩ :=
    slot_exact m z.1 z.2 search.frames search.tree search.separate search.apart search.root null
  obtain ⟨w, up, rt, store, sep, returned, saved⟩ :=
    unwind_runs b publish.frames (placed p z.1) publish.tree publish.separate publish.apart publish.head publish.root
  have prev (j : Fin 16) (lo : 5 ≤ j.val) (n9 : j ≠ 9) (n10 : j ≠ 10) (n11 : j ≠ 11) (n12 : j ≠ 12) :
      w.reg j = initial.reg j :=
    (saved _ lo n10 n11).trans ((publish.saved _ (by omega)).trans (search.saved _ lo n9 n12))
  let raw := recover z.2 (placed p z.1)
  obtain ⟨u, ev, root', idx, sep', endFrame⟩ := finish_exec w raw t.isRed rt
    (prev 7 (by decide) (by decide) (by decide) (by decide) (by decide))
    (prev 15 (by decide) (by decide) (by decide) (by decide) (by decide)) store sep
  have done_ : changed t p key = finalTree t.isRed raw := by
    change finalTree _ (recover (locate key (key p.data) t []).2 (placed p (locate key (key p.data) t []).1)) = _
    rw [pdata]
  have initialNames : stackNames z.2 ∪ names z.1 = names t := by
    simpa only [stackNames, Finset.empty_union] using locate_names key (key (s.reg 5)) t []
  have finalNames : names (finalTree t.isRed raw) = names raw := by
    cases t.isRed with | black => rfl | red => exact (paint_rewrite black raw).keys
  have rawNames : names raw = stackNames z.2 ∪ names (placed p z.1) := recover_names z.2 (placed p z.1)
  have hpNotS : p.addr ∉ s.heap.keys := by
    intro hm
    have hnotT_or : p.addr ∈ names t ∨ p.addr ∉ names t := Classical.em _
    have hinM : p.addr ∈ m.heap.keys := by
      rcases hnotT_or with ht | hnt
      · have : p.addr ∈ stackNames z.2 ∪ names z.1 := initialNames.symm ▸ ht
        rcases Finset.mem_union.mp this with h1 | h2
        · exact search.frames.live h1
        · exact search.tree.live h2
      · obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hm)
        exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((search.frame p.addr hnt).trans rd))
    exact fresh_free m.heap hinM
  have hNewOrOld : ∀ i ∈ names (changed t p key), i ∈ names t ∨ i ∉ s.heap.keys := by
    intro i hi
    rw [done_, finalNames, rawNames] at hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact .inl (initialNames ▸ Finset.mem_union_left _ h1)
    · rcases hbIn i h2 with h2' | rfl
      · exact .inl (initialNames ▸ Finset.mem_union_right _ h2')
      · exact .inr hpNotS
  have hdisRest : Disjoint (names (changed t p key)) rest4.keys := by
    rw [Finset.disjoint_left]; intro i hi hrest
    rcases hNewOrOld i hi with ht | hns
    · exact hdis i (Finmap.mem_keys.mp (hrbKeys.symm ▸ ht)) (Finmap.mem_keys.mp hrest)
    · exact hns (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hrest)
  have hOutRest : ∀ i ∉ names (changed t p key), u.heap.lookup i = rest4.lookup i := by
    intro i hi
    have hniRaw : i ∉ names raw := by rwa [done_, finalNames] at hi
    have hniUnion : i ∉ stackNames z.2 ∪ names (placed p z.1) := rawNames ▸ hniRaw
    have h1 := Finset.notMem_union.mp hniUnion
    have hniT : i ∉ names t := by
      intro ht
      have hsp := Finset.mem_union.mp (initialNames.symm ▸ ht)
      rcases hsp with hs | hz
      · exact h1.1 hs
      · cases hz1 : z.1 with
        | nil => rw [hz1] at hz; simp [names] at hz
        | node c l v r =>
          rw [hz1] at hz; exact h1.2 (by simpa [hz1, placed, names] using hz)
    have heqS : u.heap.lookup i = s.heap.lookup i :=
      (endFrame i hniRaw).trans ((returned i hniUnion).trans ((hbOut i h1.2).trans (search.frame i hniT)))
    have hnotRb : i ∉ rb4 := fun m => hniT (hrbKeys ▸ Finmap.mem_keys.mpr m)
    rw [heqS, hheap, Finmap.lookup_union_right hnotRb]
  have hSsub : names (changed t p key) ⊆ u.heap.keys := (done_ ▸ idx).live
  obtain ⟨hpart, hdis', hkeys'⟩ := restrictRows_partition hSsub hdisRest hOutRest
  have hstRb' : Stored (restrictRows u.heap (names (changed t p key))) (changed t p key) :=
    (done_ ▸ idx).mono fun i hi => by rw [restrictRows_lookup, ite_eq_left hi]
  have hdisIds : Disjoint ids (names (changed t p key)) := by
    rw [Finset.disjoint_left]; intro i hi hmem
    rcases hNewOrOld i hmem with ht | hns
    · exact Finset.disjoint_left.mp index.disjoint hi ht
    · obtain ⟨_, rd, _⟩ := index.table i hi
      exact hns (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have szM : m.size = s.size := search.size
  have szB : b.size ≤ s.size + 1 := publish.retained.trans (Nat.add_le_add_right szM.le _)
  have szW := up.output_size
  have stackBound : z.2.length ≤ t.depth := by simpa [z] using locate_depth key (key (s.reg 5)) t []
  have boot := (beginInsert.sound 0 (begin_exec s t index.stored ptr)).1
  have last := (finishRoot.sound 0 ev).1
  have whole := Routine.seq_runs 0 boot (Routine.seq_runs 0 down (Routine.seq_runs 0 put_ (Routine.seq_runs 0 up last)))
  refine ⟨u, p, restrictRows u.heap (names (changed t p key)), pdata, ?_, done_ ▸ root',
    hpart, hdis', hkeys', hstRb', done_ ▸ sep', references_changed index.references p (pdata ▸ new_) key,
    hdisIds, hNewOrOld⟩
  apply whole.mono
  · have pathCost := Nat.mul_le_mul_left (returnBody.cost + 2) stackBound
    dsimp only [insertionRate]
    rw [Nat.mul_succ (beginInsert.cost + descentBody.cost + returnBody.cost + (mark 4).cost + finishRoot.cost + 24)]
    rw [Nat.mul_succ (descentBody.cost + 2)]
    nlinarith [Nat.zero_le (((mark 4).cost + beginInsert.cost + finishRoot.cost + 20) * t.depth)]
  · change max s.size (max s.size (max (m.size + 1) (max b.size w.size))) ≤ s.size + 1
    omega

private theorem freeSlot_runs' (s : Mem) (a : ℕ) (ptr : s.reg 3 = .ptr a) (live : a ∈ s.heap) :
    freeSlot.Runs s { s with heap := s.heap.erase a } 1 s.size := by
  let z : Mem := { s with heap := s.heap.erase a }
  have drop : freeSlot.machine.step (freeSlot.state freeSlot.first s) = some (freeSlot.state (1 : Fin 2) z) := by
    simp [freeSlot, Routine.machine, Routine.state, PointerMachine.step, z, ptr, live]
  have shrink : z.size ≤ s.size := by
    change (s.heap.erase a).keys.card ≤ s.heap.keys.card
    rw [Finmap.keys_erase]; exact Finset.card_erase_le
  exact ⟨(1 : Fin 2), rfl, (Trace.step drop (.refl _)).weaken le_rfl (max_le le_rfl shrink)⟩

private theorem cutSlot_exact (s : Mem) (t : Tree) (fs : List Crumb)
    (zip : Zipper s t fs) (zero : s.reg 15 = .nil) :
    ∃ u, cutSlot.Runs s u ((2 * spliceRate + 20) * (t.depth + 1)) s.size ∧
      Zipper u (withoutRoot t) fs ∧ u.reg 13 = colorWord t.isBlack ∧ u.reg 15 = .nil ∧
      Outside s.heap u.heap (names t) ∧
      (∀ i ∈ names t, i ∉ names (withoutRoot t) → u.heap.lookup i = none) := by
  let m := s.put 14 (s.reg 4)
  have save := ((assign (.copy 4 14) : Code).sound 0 (show _ = some m from rfl)).1
  cases t with
  | nil =>
    let u := m.put 13 (.scalar 1)
    have test : (Comparison.equal 0 15).target m = some true := by
      simp [Comparison.target, m, Store.put, zip.ptr, root, zero]
    have mark_ := ((Merger.Physical.BridgeCode.set 13 1 : Code).sound 0 (show _ = some u from rfl)).1
    have run := Routine.seq_runs 0 save (Routine.branch_runs (Q := dropRoot) test mark_)
    exact ⟨u, run.mono (by change 4 ≤ (2 * spliceRate + 20) * (0 + 1); omega)
      (by change max s.size (max s.size s.size) ≤ s.size; simp),
      ⟨zip.ptr, .nil, trivial, zip.stack, zip.disjoint⟩, rfl, zero, fun _ _ => rfl,
      fun i hi => by simp [names] at hi⟩
  | node c l v r =>
    obtain ⟨rd, hl, hr⟩ := stored_node (dir := false) |>.mp zip.stored
    change s.heap.lookup v.addr = some (record c l v r) at rd
    obtain ⟨vl, vr, dis, ls, rs⟩ := zip.separate
    let b := (((m.put 13 (colorWord c)).put 3 (.ptr v.addr)).put 0 (root l)).put 8 (root r)
    have ptr : s.reg 0 = .ptr v.addr := zip.ptr
    have test : (Comparison.equal 0 15).target m = some false := by
      simp [Comparison.target, m, Store.put, ptr, zero]
    have reads : readChildren.exec m = some b := by
      simp [readChildren, ops, Script.exec, Atom.exec, Assignment.eval, b, m, Store.put, ptr, rd, record,
        IntervalTree.BTree.Addressed.DirectoryMachine.row]
    let z : Mem := { b with heap := s.heap.erase v.addr }
    have drop := freeSlot_runs' b v.addr rfl (Finmap.mem_of_lookup_eq_some rd)
    have noChange (i) (neq : i ≠ v.addr) : z.heap.lookup i = s.heap.lookup i := Finmap.lookup_erase_ne neq
    obtain ⟨w, run, rt, tree, sep, fr, bit, head, null⟩ := splice_runs z l r
      (hl.mono (fun i hi => noChange i (fun e => vl (e ▸ hi))))
      (hr.mono (fun i hi => noChange i (fun e => vr (e ▸ hi)))) ls rs dis rfl rfl
    let u := w.put 4 (w.reg 14)
    have restored := ((assign (.copy 14 4) : Code).sound 0 (show _ = some u from rfl)).1
    have frame : Outside s.heap u.heap (names (.node c l v r)) := by
      intro i hi
      simp only [names, Finset.mem_insert, not_or] at hi
      exact (fr i hi.2).trans (noChange i hi.1)
    have hVgone : u.heap.lookup v.addr = none := by
      have hvNotLR : v.addr ∉ names l ∪ names r := by simp [vl, vr]
      exact (fr v.addr hvNotLR).trans (Finmap.lookup_erase v.addr s.heap)
    have hgone : ∀ i ∈ names (.node c l v r), i ∉ names (withoutRoot (.node c l v r)) → u.heap.lookup i = none := by
      intro i hi hnot
      simp only [names, Finset.mem_insert, Finset.mem_union] at hi
      simp only [withoutRoot, names_append, Finset.mem_union, not_or] at hnot
      rcases hi with rfl | hL | hR
      · exact hVgone
      · exact False.elim (hnot.1 hL)
      · exact False.elim (hnot.2 hR)
    have sub := names_withoutRoot (.node c l v r)
    have st : u.reg 4 = s.reg 4 := head
    refine ⟨u, ?_, ⟨rt, tree, sep, ?_, zip.disjoint.mono_left sub⟩, bit, null, frame, hgone⟩
    · have all_ := Routine.seq_runs 0 save (Routine.branch_runs (P := ((Merger.Physical.BridgeCode.set 13 1 : Code).code 0)) test
        (Routine.seq_runs 0 (readChildren.sound 0 reads).1 (Routine.seq_runs 0 drop (Routine.seq_runs 0 run restored))))
      apply all_.mono
      · dsimp only [Script.cost, readChildren, ops, assign]
        have cap := Nat.mul_le_mul_left spliceRate
          (show l.depth + r.depth + 1 ≤ 2 * ((.node c l v r : Tree).depth + 1) by simp [depth]; omega)
        nlinarith
      · have sz : z.size ≤ s.size := drop.output_size
        have sz' : w.size ≤ z.size := run.output_size
        change max s.size (max s.size (max s.size (max s.size (max z.size w.size)))) ≤ s.size
        omega
    · rw [st]; exact zip.stack.mono (fun i hi => frame i (fun a => Finset.disjoint_left.mp zip.disjoint a hi))

theorem deletion_runs_exact {key : Word → ℝ} {ids t} (s : Mem) (k : ℝ)
    {rb4 rest4 : Rows 4} (hheap : s.heap = rb4 ∪ rest4) (hdis : rb4.Disjoint rest4)
    (hrbKeys : rb4.keys = names t)
    (index : Index key ids s.heap t)
    (ptr : s.reg 0 = root t) (input : s.reg 6 = .scalar k) :
    ∃ u rb4', DCH.Columns.TreeMachine.deletion.Runs s u (deletionRate * (t.depth + 1)) s.size ∧
      u.reg 0 = root (erased t k key) ∧
      u.heap = rb4' ∪ rest4 ∧ rb4'.Disjoint rest4 ∧
      rb4'.keys = names (erased t k key) ∧
      Stored rb4' (erased t k key) ∧
      Separate (erased t k key) ∧
      References ids (erased t k key) ∧
      Disjoint ids (names (erased t k key)) := by
  let a := initialized s t
  let z := locate key k t []
  obtain ⟨m, down, search⟩ := descent_runs a t [] k key ids index.table index.references index.disjoint
    index.stored index.separate (by simp [stackNames]) .nil ptr input rfl rfl
  have zip : Zipper m z.1 z.2 := ⟨search.root, search.tree, search.separate, search.frames, search.apart⟩
  obtain ⟨b, cut, sub, bit, zero, inside, hgone⟩ :=
    cutSlot_exact m z.1 z.2 zip (search.saved 15 (by decide) (by decide) (by decide))
  let raw := eraseRecover z.2 z.1.isBlack (withoutRoot z.1)
  obtain ⟨w, up, top, asc⟩ := eraseReturn_runs b z.2 (withoutRoot z.1) z.1.isBlack sub bit zero
  have recolor := paint_rewrite black raw
  obtain ⟨u, finish, head, tree, _, frame⟩ := recolor.exec w top.stored top.separate top.ptr
  have own : stackNames z.2 ∪ names z.1 = names t := by
    simpa only [stackNames, Finset.empty_union] using locate_names key k t []
  have rawNames : names raw = stackNames z.2 ∪ names (withoutRoot z.1) := eraseRecover_names ..
  have erasedKeys : names (erased t k key) = names raw := recolor.keys
  have subNames : names (erased t k key) ⊆ names t := erased_names t k key
  have hdisRest : Disjoint (names (erased t k key)) rest4.keys := by
    rw [Finset.disjoint_left]; intro i hi hrest
    exact hdis i (Finmap.mem_keys.mp (hrbKeys.symm ▸ subNames hi)) (Finmap.mem_keys.mp hrest)
  have hOutRest : ∀ i ∉ names (erased t k key), u.heap.lookup i = rest4.lookup i := by
    intro i hi
    have hniRaw : i ∉ names raw := erasedKeys ▸ hi
    have hniUnion : i ∉ stackNames z.2 ∪ names (withoutRoot z.1) := rawNames ▸ hniRaw
    have hstep1 : u.heap.lookup i = b.heap.lookup i :=
      (frame i hniRaw).trans (asc i hniUnion)
    by_cases hiT : i ∈ names t
    · have h1 := Finset.notMem_union.mp hniUnion
      have hiZ1 : i ∈ names z.1 := (Finset.mem_union.mp (own.symm ▸ hiT)).resolve_left h1.1
      have hnone : b.heap.lookup i = none := hgone i hiZ1 h1.2
      have hnotRest : i ∉ rest4 := fun mr =>
        hdis i (Finmap.mem_keys.mp (hrbKeys.symm ▸ hiT)) mr
      rw [hstep1, hnone, Finmap.lookup_eq_none.mpr hnotRest]
    · have hniZ1 : i ∉ names z.1 := fun h => hiT (own ▸ Finset.mem_union_right _ h)
      have heqS : u.heap.lookup i = s.heap.lookup i :=
        hstep1.trans ((inside i hniZ1).trans (search.frame i hiT))
      have hnotRb : i ∉ rb4 := fun mr => hiT (hrbKeys ▸ Finmap.mem_keys.mpr mr)
      rw [heqS, hheap, Finmap.lookup_union_right hnotRb]
  have hSsub : names (erased t k key) ⊆ u.heap.keys := tree.live
  obtain ⟨hpart, hdis', hkeys'⟩ := restrictRows_partition hSsub hdisRest hOutRest
  have hstRb' : Stored (restrictRows u.heap (names (erased t k key))) (erased t k key) :=
    tree.mono fun i hi => by
      rw [restrictRows_lookup, ite_eq_left (show i ∈ names (erased t k key) from hi)]
  refine ⟨u, restrictRows u.heap (names (erased t k key)), ?_, head, hpart, hdis', hkeys', hstRb',
    recolor.separate top.separate, references_erased index.references k key, index.disjoint.mono_right subNames⟩
  have run := Routine.seq_runs 0 (beginInsert.sound 0 (begin_exec s t index.stored ptr)).1
    (Routine.seq_runs 0 down (Routine.seq_runs 0 cut (Routine.seq_runs 0 up ((paint black).sound 0 finish).1)))
  apply run.mono
  · have ca := Nat.mul_le_mul_left (2 * spliceRate + 20) (Nat.add_le_add_right (locate_focus_depth key k t []) 1)
    have length : z.2.length ≤ t.depth := by simpa using locate_depth key k t []
    have cb := Nat.mul_le_mul_left (eraseBody.cost + 2) length
    change (2 * spliceRate + 20) * (z.1.depth + 1) ≤ _ at ca
    unfold deletionRate
    nlinarith [Nat.zero_le ((beginInsert.cost + (mark 4).cost + (paint black).cost + 8) * t.depth)]
  · have msize : m.size = s.size := search.size
    have sz := cut.output_size
    have sz' := up.output_size
    change max s.size (max s.size (max m.size (max b.size w.size))) ≤ s.size
    omega

end Exact4

/-! ### 3. Widened `4 → 12` Red-Black Insertion & Deletion (`Barrier.widen_framed 8`) -/

section Widened12

/-- Widened 12-field red-black insertion (`16 + 1 = 17` registers). -/
def rbInsert12 : Routine 17 12 := Barrier.widen DCH.Columns.TreeMachine.insertion 8

/-- Widened 12-field red-black deletion (`16 + 1 = 17` registers). -/
def rbDelete12 : Routine 17 12 := Barrier.widen DCH.Columns.TreeMachine.deletion 8

theorem rbInsert12_runs {key : Word → ℝ} {ids : Finset ℕ} {t : Tree}
    (s : PointerMachine.Store 17 12)
    {rbRows payload frame : Rows 12}
    (hheap : s.heap = rbRows ∪ payload ∪ frame)
    (hdisRP : rbRows.Disjoint payload) (hdisRF : rbRows.Disjoint frame) (hdisPF : payload.Disjoint frame)
    (hrbKeys : rbRows.keys = names t)
    (hst : Stored (Barrier.projectN 8 rbRows) t)
    (hsep : Separate t) (href : References ids t) (hdisIds : Disjoint ids (names t))
    (hen : ExtraNil4 rbRows)
    (hidsSub : ids ⊆ payload.keys)
    (htab : Table (Barrier.projectN 8 payload) ids key)
    (hc4P : Closed4 (rbRows.keys ∪ payload.keys) payload)
    (hreg0 : s.reg ⟨0, by decide⟩ = root t)
    (hreg5 : ∃ i ∈ ids, s.reg ⟨5, by decide⟩ = .ptr i)
    (hreg6 : s.reg ⟨6, by decide⟩ = .scalar (key (s.reg ⟨5, by decide⟩)))
    (hregsOther : ∀ r : Fin 16, r ≠ 0 → r ≠ 5 → r ≠ 6 → s.reg (Fin.castAdd 1 r) = .nil) :
    ∃ u p rbRows', p.data = s.reg ⟨5, by decide⟩ ∧
      rbInsert12.Runs s u (insertionRate * (t.depth + 1) + 4) (s.size + 2) ∧
      u.reg ⟨0, by decide⟩ = root (changed t p key) ∧
      u.heap = rbRows' ∪ payload ∪ frame ∧
      rbRows'.Disjoint payload ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names (changed t p key) ∧
      Stored (Barrier.projectN 8 rbRows') (changed t p key) ∧
      Separate (changed t p key) ∧
      References ids (changed t p key) ∧
      Disjoint ids (names (changed t p key)) ∧
      ExtraNil4 rbRows' := by
  let owned := rbRows ∪ payload
  have hdisOF : owned.Disjoint frame := rows_disjoint_union_left.mpr ⟨hdisRF, hdisPF⟩
  have hownKeys : owned.keys = rbRows.keys ∪ payload.keys := Finmap.keys_union
  have hregs : ∀ r : Fin 16, ∀ a, s.reg (Fin.castAdd 1 r) = .ptr a → a ∈ owned.keys := by
    intro r a hptr
    by_cases h0 : r = 0
    · subst h0
      have hr0 : s.reg (Fin.castAdd 1 (0 : Fin 16)) = root t := hreg0
      rw [hr0] at hptr
      cases t with
      | nil => simp [root] at hptr
      | node _ _ v _ =>
        simp [root] at hptr; subst hptr
        rw [hownKeys]; exact Finset.mem_union_left _ (hrbKeys.symm ▸ by simp [names])
    · by_cases h5 : r = 5
      · subst h5
        obtain ⟨i, hi, hi5⟩ := hreg5
        have : s.reg (Fin.castAdd 1 (5 : Fin 16)) = .ptr i := hi5
        rw [this] at hptr; obtain rfl := Word.ptr.inj hptr
        rw [hownKeys]; exact Finset.mem_union_right _ (hidsSub hi)
      · by_cases h6 : r = 6
        · subst h6
          have : s.reg (Fin.castAdd 1 (6 : Fin 16)) = .scalar (key (s.reg ⟨5, by decide⟩)) := hreg6
          rw [this] at hptr; cases hptr
        · rw [hregsOther r h0 h5 h6] at hptr; cases hptr
  have hc4R : Closed4 (rbRows.keys ∪ payload.keys) rbRows := by
    have h1 := stored_closed4 hrbKeys hst href
    intro i row rd f a hptr
    rcases Finset.mem_union.mp (h1 i row rd f a hptr) with hR | hI
    · exact Finset.mem_union_left _ hR
    · exact Finset.mem_union_right _ (hidsSub hI)
  have hown : ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 4, ∀ a, row (Fin.castAdd 8 f) = .ptr a → a ∈ owned.keys := by
    intro i row rd f a hptr
    rw [hownKeys]
    by_cases hi : i ∈ rbRows
    · rw [Finmap.lookup_union_left hi] at rd; exact hc4R i row rd f a hptr
    · rw [Finmap.lookup_union_right hi] at rd; exact hc4P i row rd f a hptr
  -- Construct 4-field base store with barrier row `g`
  let g := s.heap.keys.sup Nat.succ
  have hgFresh : g ∉ s.heap.keys := fresh_notMem s.heap
  have hgNotR : g ∉ rbRows.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have hgNotP : g ∉ payload.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have hgNotF : g ∉ frame.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let rb4 := Barrier.projectN 8 rbRows
  let rest4 := (Barrier.projectN 8 payload ∪ Barrier.projectN 8 frame).insert g (fun _ => .nil)
  let base : Mem := ⟨(s.base (K := 1)).reg, (Barrier.projectN 8 s.heap).insert g (fun _ => .nil)⟩
  have hdisRP4 : rb4.Disjoint (Barrier.projectN 8 payload) := Barrier.projectN_disjoint 8 hdisRP
  have hdisRF4 : rb4.Disjoint (Barrier.projectN 8 frame) := Barrier.projectN_disjoint 8 hdisRF
  have hdisPF4 : (Barrier.projectN 8 payload).Disjoint (Barrier.projectN 8 frame) := Barrier.projectN_disjoint 8 hdisPF
  have hdisRest4 : rb4.Disjoint rest4 := by
    intro i hi1 hi2
    have h1 : i ∈ rbRows.keys := Barrier.projectN_keys 8 rbRows ▸ Finmap.mem_keys.mpr hi1
    rcases Finmap.mem_insert.mp hi2 with rfl | h2
    · exact hgNotR h1
    · rcases Finmap.mem_union.mp h2 with hP | hF
      · exact hdisRP i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Barrier.projectN_keys 8 payload ▸ Finmap.mem_keys.mpr hP))
      · exact hdisRF i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Barrier.projectN_keys 8 frame ▸ Finmap.mem_keys.mpr hF))
  have hbaseHeap : base.heap = rb4 ∪ rest4 := by
    apply Finmap.ext_lookup; intro i
    by_cases hig : i = g
    · subst hig
      have hnr : g ∉ rb4 := fun m => hgNotR (Barrier.projectN_keys 8 rbRows ▸ Finmap.mem_keys.mpr m)
      simp [base, rest4, Finmap.lookup_union_right hnr]
    · simp only [base, rest4, Finmap.lookup_insert_of_ne _ hig, hheap, Barrier.projectN_union]
      by_cases hr : i ∈ rb4
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)),
            Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_insert_of_ne _ hig]
        by_cases hp : i ∈ Barrier.projectN 8 payload
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)),
              Finmap.lookup_union_right hr, Finmap.lookup_union_left hp]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr hp),
              Finmap.lookup_union_right hp]
  have hrb4Keys : rb4.keys = names t := by rw [Barrier.projectN_keys, hrbKeys]
  have hstBase : Stored base.heap t := hst.mono fun i hi => by
    have hm : i ∈ rb4 := Finmap.mem_keys.mp (hrb4Keys.symm ▸ hi)
    rw [hbaseHeap, Finmap.lookup_union_left hm]
  have htabBase : Table base.heap ids key := by
    intro i hi
    obtain ⟨w, rd, h0⟩ := htab i hi
    have hmp : i ∈ Barrier.projectN 8 payload := Finmap.mem_of_lookup_eq_some rd
    have hnr : i ∉ rb4 := fun m => hdisRP4 i m hmp
    have hng : i ≠ g := fun eq => hgNotP (eq ▸ hidsSub hi)
    refine ⟨w, ?_, h0⟩
    rw [hbaseHeap, Finmap.lookup_union_right hnr]
    simp only [rest4, Finmap.lookup_insert_of_ne _ hng, Finmap.lookup_union_left hmp, rd]
  have hbaseIdx : Index key ids base.heap t := ⟨hstBase, hsep, htabBase, href, hdisIds⟩
  obtain ⟨u4, p, rb4', hpData, hrun4, hu4Reg0, hu4Heap, hdisU4, hrb4'Keys, hst4', hsep', href', hdisIds', hNewOrOld⟩ :=
    insertion_runs_exact base hbaseHeap hdisRest4 hrb4Keys hbaseIdx hreg0 hreg5 hreg6
  obtain ⟨hwiden, hgLive, hprojOut, hframeOut, houtLk⟩ :=
    Barrier.widen_framed DCH.Columns.TreeMachine.insertion 8 s hheap hdisOF hregs hown hrun4
  set outHeap := (RecordFields.heap (Barrier.extraN 8 s.heap) u4.heap).erase g
  set outReg : Fin 17 → Word :=
    (PointerMachine.Store.extend (R := 16) (K := 1) (F := 12) ⟨u4.reg, outHeap⟩ (fun _ => .ptr g)).reg
  have hgNotRb4' : g ∉ rb4'.keys := fun m => hdisU4 g (Finmap.mem_keys.mp m) (Finmap.mem_insert.mpr (.inl rfl))
  have hrb4'SubOut : names (changed t p key) ⊆ outHeap.keys := by
    intro i hi
    have hmemU4 : i ∈ u4.heap.keys := by
      rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
    have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
    rw [Finmap.keys_erase, Finset.mem_erase]
    exact ⟨hneG, by simpa [RecordFields.keys] using hmemU4⟩
  have hdisOutPF : Disjoint (names (changed t p key)) (payload ∪ frame).keys := by
    rw [Finset.disjoint_left]; intro i hi hpf
    have hmemRb4' : i ∈ rb4' := Finmap.mem_keys.mp (hrb4'Keys.symm ▸ hi)
    have hmemRest4 : i ∈ rest4 := by
      rw [Finmap.keys_union] at hpf
      refine Finmap.mem_insert.mpr (.inr ?_)
      rcases Finset.mem_union.mp hpf with hP | hF
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Barrier.projectN_keys 8 payload ▸ hP)))
      · exact Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (Barrier.projectN_keys 8 frame ▸ hF)))
    exact hdisU4 i hmemRb4' hmemRest4
  have houtRest : ∀ i ∉ names (changed t p key), outHeap.lookup i = (payload ∪ frame).lookup i := by
    intro i hi
    by_cases hig : i = g
    · subst hig
      have hnpf : g ∉ payload ∪ frame := fun m => by
        rcases Finmap.mem_union.mp m with hP | hF
        · exact hgNotP (Finmap.mem_keys.mpr hP)
        · exact hgNotF (Finmap.mem_keys.mpr hF)
      rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr hnpf]
    · have hnotRb4' : i ∉ rb4' := fun m => hi (hrb4'Keys ▸ Finmap.mem_keys.mpr m)
      have hu4Lk : u4.heap.lookup i = (Barrier.projectN 8 (payload ∪ frame)).lookup i := by
        rw [hu4Heap, Finmap.lookup_union_right hnotRb4']
        simp only [rest4, Finmap.lookup_insert_of_ne _ hig, Barrier.projectN_union]
      rw [Finmap.lookup_erase_ne hig, RecordFields.lookup, hu4Lk, Barrier.projectN_lookup]
      cases hpf : (payload ∪ frame).lookup i with
      | none => rfl
      | some row =>
        have hnotRb : i ∉ rbRows := fun m => by
          rcases Finmap.mem_union.mp (Finmap.mem_of_lookup_eq_some hpf) with hP | hF
          · exact hdisRP i m hP
          · exact hdisRF i m hF
        have hsLk : s.heap.lookup i = some row := by
          rw [hheap]
          rcases Finmap.mem_union.mp (Finmap.mem_of_lookup_eq_some hpf) with hP | hF
          · rw [Finmap.lookup_union_left hP] at hpf
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hP)),
                Finmap.lookup_union_right hnotRb, hpf]
          · have hnotP : i ∉ payload := fun m => hdisPF i m hF
            rw [Finmap.lookup_union_right hnotP] at hpf
            rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnotRb hnotP), hpf]
        simp only [Option.map_some, Barrier.extraN, hsLk, Barrier.extend_split]
  obtain ⟨hpart, hdisOut', hkeysOut'⟩ := restrictRows_partition hrb4'SubOut hdisOutPF houtRest
  let rbRows' := restrictRows outHeap (names (changed t p key))
  have hdisR'P : rbRows'.Disjoint payload := fun i h1 h2 => hdisOut' i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR'F : rbRows'.Disjoint frame := fun i h1 h2 => hdisOut' i h1 (Finmap.mem_union.mpr (.inr h2))
  have houtEq : outHeap = rbRows' ∪ payload ∪ frame := by
    rw [hpart]; apply Finmap.ext_lookup; intro i
    by_cases h1 : i ∈ rbRows'
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)),
          Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases h2 : i ∈ payload
      · rw [Finmap.lookup_union_left h2, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)),
            Finmap.lookup_union_right h1]
      · rw [Finmap.lookup_union_right h2, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)]
  have hprojRb' : Barrier.projectN 8 rbRows' = rb4' := by
    apply Finmap.ext_lookup; intro i
    rw [Barrier.projectN_lookup, restrictRows_lookup]
    by_cases hi : i ∈ names (changed t p key)
    · have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
      have hmemU4 : i ∈ u4.heap.keys := by
        rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
      rw [ite_eq_left hi, houtLk i hmemU4 hneG, Option.map_map]
      have hrb4'Mem : i ∈ rb4' := Finmap.mem_keys.mp (hrb4'Keys.symm ▸ hi)
      rw [hu4Heap, Finmap.lookup_union_left hrb4'Mem]
      cases hlk : rb4'.lookup i with
      | none => exact False.elim (Finmap.mem_iff.mp hrb4'Mem |>.elim fun _ hr => by rw [hlk] at hr; cases hr)
      | some r4 =>
        simp only [Option.map_some, Function.comp_apply]
        congr 1; funext j; simp [Barrier.projectRow, RecordFields.first]
    · rw [ite_eq_right hi, Option.map_none, Finmap.lookup_eq_none.mpr (fun m => hi (hrb4'Keys ▸ Finmap.mem_keys.mpr m))]
  have hen' : ExtraNil4 rbRows' := by
    intro i row rd j
    rw [restrictRows_lookup] at rd
    split at rd
    next hi =>
      have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
      have hmemU4 : i ∈ u4.heap.keys := by
        rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
      rw [houtLk i hmemU4 hneG] at rd
      obtain ⟨r4, _, rfl⟩ := Option.map_eq_some_iff.mp rd
      rw [RecordFields.last]
      rcases hNewOrOld i hi with hOld | hNotBase
      · have hmemRb : i ∈ rbRows := Finmap.mem_keys.mp (hrbKeys.symm ▸ hOld)
        obtain ⟨oldRow, rdOld⟩ := Finmap.mem_iff.mp hmemRb
        have hsLk : s.heap.lookup i = some oldRow := by
          rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmemRb)),
              Finmap.lookup_union_left hmemRb, rdOld]
        simpa [Barrier.extraN, hsLk, Barrier.extraRow] using hen i oldRow rdOld j
      · have hnotS : i ∉ s.heap.keys := fun hm => by
          apply hNotBase
          have hk : base.heap.keys = insert g (Barrier.projectN 8 s.heap).keys := by
            ext x; simp only [base, Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]
          rw [hk, Finset.mem_insert, Barrier.projectN_keys]
          exact .inr hm
        rw [Barrier.extraN_outside 8 s.heap hnotS]
    next => cases rd
  have hbaseSize : base.size = s.size + 1 := by
    change ((Barrier.projectN 8 s.heap).insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : ((Barrier.projectN 8 s.heap).insert g (fun _ => .nil)).keys =
        insert g (Barrier.projectN 8 s.heap).keys := by
      ext x; simp only [Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]
    rw [hk, Finset.card_insert_of_notMem (by simpa using hgFresh), Barrier.projectN_keys]
  refine ⟨⟨outReg, outHeap⟩, p, rbRows', hpData,
    hwiden.mono le_rfl (by rw [hbaseSize]; omega), ?_, houtEq, hdisR'P, hdisR'F, hkeysOut',
    hprojRb'.symm ▸ hst4', hsep', href', hdisIds', hen'⟩
  change outReg (Fin.castAdd 1 (0 : Fin 16)) = _
  simp only [outReg, PointerMachine.Store.extend, Fin.addCases_left, hu4Reg0]

theorem rbDelete12_runs {key : Word → ℝ} {ids : Finset ℕ} {t : Tree}
    (s : PointerMachine.Store 17 12) (k : ℝ)
    {rbRows payload frame : Rows 12}
    (hheap : s.heap = rbRows ∪ payload ∪ frame)
    (hdisRP : rbRows.Disjoint payload) (hdisRF : rbRows.Disjoint frame) (hdisPF : payload.Disjoint frame)
    (hrbKeys : rbRows.keys = names t)
    (hst : Stored (Barrier.projectN 8 rbRows) t)
    (hsep : Separate t) (href : References ids t) (hdisIds : Disjoint ids (names t))
    (hen : ExtraNil4 rbRows)
    (hidsSub : ids ⊆ payload.keys)
    (htab : Table (Barrier.projectN 8 payload) ids key)
    (hc4P : Closed4 (rbRows.keys ∪ payload.keys) payload)
    (hreg0 : s.reg ⟨0, by decide⟩ = root t)
    (hreg6 : s.reg ⟨6, by decide⟩ = .scalar k)
    (hregsOther : ∀ r : Fin 16, r ≠ 0 → r ≠ 6 → s.reg (Fin.castAdd 1 r) = .nil) :
    ∃ u rbRows',
      rbDelete12.Runs s u (deletionRate * (t.depth + 1) + 4) (s.size + 1) ∧
      u.reg ⟨0, by decide⟩ = root (erased t k key) ∧
      u.heap = rbRows' ∪ payload ∪ frame ∧
      rbRows'.Disjoint payload ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names (erased t k key) ∧
      Stored (Barrier.projectN 8 rbRows') (erased t k key) ∧
      Separate (erased t k key) ∧
      References ids (erased t k key) ∧
      Disjoint ids (names (erased t k key)) ∧
      ExtraNil4 rbRows' := by
  let owned := rbRows ∪ payload
  have hdisOF : owned.Disjoint frame := rows_disjoint_union_left.mpr ⟨hdisRF, hdisPF⟩
  have hownKeys : owned.keys = rbRows.keys ∪ payload.keys := Finmap.keys_union
  have hregs : ∀ r : Fin 16, ∀ a, s.reg (Fin.castAdd 1 r) = .ptr a → a ∈ owned.keys := by
    intro r a hptr
    by_cases h0 : r = 0
    · subst h0
      have hr0 : s.reg (Fin.castAdd 1 (0 : Fin 16)) = root t := hreg0
      rw [hr0] at hptr
      cases t with
      | nil => simp [root] at hptr
      | node _ _ v _ =>
        simp [root] at hptr; subst hptr
        rw [hownKeys]; exact Finset.mem_union_left _ (hrbKeys.symm ▸ by simp [names])
    · by_cases h6 : r = 6
      · subst h6
        have : s.reg (Fin.castAdd 1 (6 : Fin 16)) = .scalar k := hreg6
        rw [this] at hptr; cases hptr
      · rw [hregsOther r h0 h6] at hptr; cases hptr
  have hc4R : Closed4 (rbRows.keys ∪ payload.keys) rbRows := by
    have h1 := stored_closed4 hrbKeys hst href
    intro i row rd f a hptr
    rcases Finset.mem_union.mp (h1 i row rd f a hptr) with hR | hI
    · exact Finset.mem_union_left _ hR
    · exact Finset.mem_union_right _ (hidsSub hI)
  have hown : ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 4, ∀ a, row (Fin.castAdd 8 f) = .ptr a → a ∈ owned.keys := by
    intro i row rd f a hptr
    rw [hownKeys]
    by_cases hi : i ∈ rbRows
    · rw [Finmap.lookup_union_left hi] at rd; exact hc4R i row rd f a hptr
    · rw [Finmap.lookup_union_right hi] at rd; exact hc4P i row rd f a hptr
  let g := s.heap.keys.sup Nat.succ
  have hgFresh : g ∉ s.heap.keys := fresh_notMem s.heap
  have hgNotR : g ∉ rbRows.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have hgNotP : g ∉ payload.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have hgNotF : g ∉ frame.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let rb4 := Barrier.projectN 8 rbRows
  let rest4 := (Barrier.projectN 8 payload ∪ Barrier.projectN 8 frame).insert g (fun _ => .nil)
  let base : Mem := ⟨(s.base (K := 1)).reg, (Barrier.projectN 8 s.heap).insert g (fun _ => .nil)⟩
  have hdisRP4 : rb4.Disjoint (Barrier.projectN 8 payload) := Barrier.projectN_disjoint 8 hdisRP
  have hdisRest4 : rb4.Disjoint rest4 := by
    intro i hi1 hi2
    have h1 : i ∈ rbRows.keys := Barrier.projectN_keys 8 rbRows ▸ Finmap.mem_keys.mpr hi1
    rcases Finmap.mem_insert.mp hi2 with rfl | h2
    · exact hgNotR h1
    · rcases Finmap.mem_union.mp h2 with hP | hF
      · exact hdisRP i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Barrier.projectN_keys 8 payload ▸ Finmap.mem_keys.mpr hP))
      · exact hdisRF i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Barrier.projectN_keys 8 frame ▸ Finmap.mem_keys.mpr hF))
  have hbaseHeap : base.heap = rb4 ∪ rest4 := by
    apply Finmap.ext_lookup; intro i
    by_cases hig : i = g
    · subst hig
      have hnr : g ∉ rb4 := fun m => hgNotR (Barrier.projectN_keys 8 rbRows ▸ Finmap.mem_keys.mpr m)
      simp [base, rest4, Finmap.lookup_union_right hnr]
    · simp only [base, rest4, Finmap.lookup_insert_of_ne _ hig, hheap, Barrier.projectN_union]
      by_cases hr : i ∈ rb4
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)),
            Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_insert_of_ne _ hig]
        by_cases hp : i ∈ Barrier.projectN 8 payload
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)),
              Finmap.lookup_union_right hr, Finmap.lookup_union_left hp]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr hp),
              Finmap.lookup_union_right hp]
  have hrb4Keys : rb4.keys = names t := by rw [Barrier.projectN_keys, hrbKeys]
  have hstBase : Stored base.heap t := hst.mono fun i hi => by
    have hm : i ∈ rb4 := Finmap.mem_keys.mp (hrb4Keys.symm ▸ hi)
    rw [hbaseHeap, Finmap.lookup_union_left hm]
  have htabBase : Table base.heap ids key := by
    intro i hi
    obtain ⟨w, rd, h0⟩ := htab i hi
    have hmp : i ∈ Barrier.projectN 8 payload := Finmap.mem_of_lookup_eq_some rd
    have hnr : i ∉ rb4 := fun m => hdisRP4 i m hmp
    have hng : i ≠ g := fun eq => hgNotP (eq ▸ hidsSub hi)
    refine ⟨w, ?_, h0⟩
    rw [hbaseHeap, Finmap.lookup_union_right hnr]
    simp only [rest4, Finmap.lookup_insert_of_ne _ hng, Finmap.lookup_union_left hmp, rd]
  have hbaseIdx : Index key ids base.heap t := ⟨hstBase, hsep, htabBase, href, hdisIds⟩
  obtain ⟨u4, rb4', hrun4, hu4Reg0, hu4Heap, hdisU4, hrb4'Keys, hst4', hsep', href', hdisIds'⟩ :=
    deletion_runs_exact base k hbaseHeap hdisRest4 hrb4Keys hbaseIdx hreg0 hreg6
  obtain ⟨hwiden, hgLive, hprojOut, hframeOut, houtLk⟩ :=
    Barrier.widen_framed DCH.Columns.TreeMachine.deletion 8 s hheap hdisOF hregs hown hrun4
  set outHeap := (RecordFields.heap (Barrier.extraN 8 s.heap) u4.heap).erase g
  set outReg : Fin 17 → Word :=
    (PointerMachine.Store.extend (R := 16) (K := 1) (F := 12) ⟨u4.reg, outHeap⟩ (fun _ => .ptr g)).reg
  have hgNotRb4' : g ∉ rb4'.keys := fun m => hdisU4 g (Finmap.mem_keys.mp m) (Finmap.mem_insert.mpr (.inl rfl))
  have hrb4'SubOut : names (erased t k key) ⊆ outHeap.keys := by
    intro i hi
    have hmemU4 : i ∈ u4.heap.keys := by
      rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
    have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
    rw [Finmap.keys_erase, Finset.mem_erase]
    exact ⟨hneG, by simpa [RecordFields.keys] using hmemU4⟩
  have hdisOutPF : Disjoint (names (erased t k key)) (payload ∪ frame).keys := by
    rw [Finset.disjoint_left]; intro i hi hpf
    have hmemRb4' : i ∈ rb4' := Finmap.mem_keys.mp (hrb4'Keys.symm ▸ hi)
    have hmemRest4 : i ∈ rest4 := by
      rw [Finmap.keys_union] at hpf
      refine Finmap.mem_insert.mpr (.inr ?_)
      rcases Finset.mem_union.mp hpf with hP | hF
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Barrier.projectN_keys 8 payload ▸ hP)))
      · exact Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (Barrier.projectN_keys 8 frame ▸ hF)))
    exact hdisU4 i hmemRb4' hmemRest4
  have houtRest : ∀ i ∉ names (erased t k key), outHeap.lookup i = (payload ∪ frame).lookup i := by
    intro i hi
    by_cases hig : i = g
    · subst hig
      have hnpf : g ∉ payload ∪ frame := fun m => by
        rcases Finmap.mem_union.mp m with hP | hF
        · exact hgNotP (Finmap.mem_keys.mpr hP)
        · exact hgNotF (Finmap.mem_keys.mpr hF)
      rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr hnpf]
    · have hnotRb4' : i ∉ rb4' := fun m => hi (hrb4'Keys ▸ Finmap.mem_keys.mpr m)
      have hu4Lk : u4.heap.lookup i = (Barrier.projectN 8 (payload ∪ frame)).lookup i := by
        rw [hu4Heap, Finmap.lookup_union_right hnotRb4']
        simp only [rest4, Finmap.lookup_insert_of_ne _ hig, Barrier.projectN_union]
      rw [Finmap.lookup_erase_ne hig, RecordFields.lookup, hu4Lk, Barrier.projectN_lookup]
      cases hpf : (payload ∪ frame).lookup i with
      | none => rfl
      | some row =>
        have hnotRb : i ∉ rbRows := fun m => by
          rcases Finmap.mem_union.mp (Finmap.mem_of_lookup_eq_some hpf) with hP | hF
          · exact hdisRP i m hP
          · exact hdisRF i m hF
        have hsLk : s.heap.lookup i = some row := by
          rw [hheap]
          rcases Finmap.mem_union.mp (Finmap.mem_of_lookup_eq_some hpf) with hP | hF
          · rw [Finmap.lookup_union_left hP] at hpf
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hP)),
                Finmap.lookup_union_right hnotRb, hpf]
          · have hnotP : i ∉ payload := fun m => hdisPF i m hF
            rw [Finmap.lookup_union_right hnotP] at hpf
            rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnotRb hnotP), hpf]
        simp only [Option.map_some, Barrier.extraN, hsLk, Barrier.extend_split]
  obtain ⟨hpart, hdisOut', hkeysOut'⟩ := restrictRows_partition hrb4'SubOut hdisOutPF houtRest
  let rbRows' := restrictRows outHeap (names (erased t k key))
  have hdisR'P : rbRows'.Disjoint payload := fun i h1 h2 => hdisOut' i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR'F : rbRows'.Disjoint frame := fun i h1 h2 => hdisOut' i h1 (Finmap.mem_union.mpr (.inr h2))
  have houtEq : outHeap = rbRows' ∪ payload ∪ frame := by
    rw [hpart]; apply Finmap.ext_lookup; intro i
    by_cases h1 : i ∈ rbRows'
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)),
          Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases h2 : i ∈ payload
      · rw [Finmap.lookup_union_left h2, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)),
            Finmap.lookup_union_right h1]
      · rw [Finmap.lookup_union_right h2, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)]
  have hprojRb' : Barrier.projectN 8 rbRows' = rb4' := by
    apply Finmap.ext_lookup; intro i
    rw [Barrier.projectN_lookup, restrictRows_lookup]
    by_cases hi : i ∈ names (erased t k key)
    · have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
      have hmemU4 : i ∈ u4.heap.keys := by
        rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
      rw [ite_eq_left hi, houtLk i hmemU4 hneG, Option.map_map]
      have hrb4'Mem : i ∈ rb4' := Finmap.mem_keys.mp (hrb4'Keys.symm ▸ hi)
      rw [hu4Heap, Finmap.lookup_union_left hrb4'Mem]
      cases hlk : rb4'.lookup i with
      | none => exact False.elim (Finmap.mem_iff.mp hrb4'Mem |>.elim fun _ hr => by rw [hlk] at hr; cases hr)
      | some r4 =>
        simp only [Option.map_some, Function.comp_apply]
        congr 1; funext j; simp [Barrier.projectRow, RecordFields.first]
    · rw [ite_eq_right hi, Option.map_none, Finmap.lookup_eq_none.mpr (fun m => hi (hrb4'Keys ▸ Finmap.mem_keys.mpr m))]
  have hen' : ExtraNil4 rbRows' := by
    intro i row rd j
    rw [restrictRows_lookup] at rd
    split at rd
    next hi =>
      have hneG : i ≠ g := fun eq => hgNotRb4' (eq ▸ hrb4'Keys.symm ▸ hi)
      have hmemU4 : i ∈ u4.heap.keys := by
        rw [hu4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ (hrb4'Keys.symm ▸ hi)
      rw [houtLk i hmemU4 hneG] at rd
      obtain ⟨r4, _, rfl⟩ := Option.map_eq_some_iff.mp rd
      rw [RecordFields.last]
      have hOld : i ∈ names t := erased_names t k key hi
      have hmemRb : i ∈ rbRows := Finmap.mem_keys.mp (hrbKeys.symm ▸ hOld)
      obtain ⟨oldRow, rdOld⟩ := Finmap.mem_iff.mp hmemRb
      have hsLk : s.heap.lookup i = some oldRow := by
        rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmemRb)),
            Finmap.lookup_union_left hmemRb, rdOld]
      simpa [Barrier.extraN, hsLk, Barrier.extraRow] using hen i oldRow rdOld j
    next => cases rd
  have hbaseSize : base.size = s.size + 1 := by
    change ((Barrier.projectN 8 s.heap).insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : ((Barrier.projectN 8 s.heap).insert g (fun _ => .nil)).keys =
        insert g (Barrier.projectN 8 s.heap).keys := by
      ext x; simp only [Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]
    rw [hk, Finset.card_insert_of_notMem (by simpa using hgFresh), Barrier.projectN_keys]
  refine ⟨⟨outReg, outHeap⟩, rbRows',
    hwiden.mono le_rfl (by rw [hbaseSize]; omega), ?_, houtEq, hdisR'P, hdisR'F, hkeysOut',
    hprojRb'.symm ▸ hst4', hsep', href', hdisIds', hen'⟩
  change outReg (Fin.castAdd 1 (0 : Fin 16)) = _
  simp only [outReg, PointerMachine.Store.extend, Fin.addCases_left, hu4Reg0]

end Widened12

/-! ### 4. Read-Only Lower-Bound Search (`rbLowerBound12`) -/

section LowerBound

/-- Pure specification of lower-bound search: finds the first payload word
whose key is `≥ k`, updating accumulator `best`. -/
def rbLowerBoundFn (key : Word → ℝ) (k : ℝ) : Tree → Option Word → Option Word
  | .nil, best => best
  | .node _ l v r, best =>
    if k < key v.data then rbLowerBoundFn key k l (some v.data)
    else if key v.data < k then rbLowerBoundFn key k r best
    else some v.data

theorem rbLowerBoundFn_spec {key : Word → ℝ} (k : ℝ) (t : Tree)
    (hord : (contents id t).Ordered (compareOn key)) (best : Option Word)
    (hbestGe : ∀ b, best = some b → k ≤ key b)
    (hbestGt : ∀ b, best = some b → ∀ w ∈ (contents id t).toList, key w < key b) :
    match rbLowerBoundFn key k t best with
    | none => best = none ∧ ∀ w ∈ (contents id t).toList, key w < k
    | some ans =>
      (ans ∈ (contents id t).toList ∨ best = some ans) ∧
      k ≤ key ans ∧
      ∀ w ∈ (contents id t).toList, k ≤ key w → key ans ≤ key w := by
  induction t generalizing best with
  | nil =>
    cases best with
    | none => simp [rbLowerBoundFn, contents, RBNode.map]
    | some b =>
      simp only [rbLowerBoundFn, contents, RBNode.map, RBNode.toList_nil, List.not_mem_nil,
        false_or, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, hbestGe b rfl⟩
  | node c l v r il ir =>
    have hord' := RBNode.Ordered.eq_2 .. ▸ hord
    obtain ⟨hLall, hRall, hordL, hordR⟩ := hord'
    have hLlt : ∀ w ∈ (contents id l).toList, key w < key v.data := by
      intro w hw
      have hm := RBNode.mem_toList.mp hw
      have hcmp := (RBNode.All_def.mp hLall w hm).1
      exact compare_lt_iff_lt.mp hcmp
    have hRgt : ∀ w ∈ (contents id r).toList, key v.data < key w := by
      intro w hw
      have hm := RBNode.mem_toList.mp hw
      have hcmp := (RBNode.All_def.mp hRall w hm).1
      exact compare_lt_iff_lt.mp hcmp
    have htoList : (contents id (.node c l v r)).toList =
        (contents id l).toList ++ v.data :: (contents id r).toList := by
      simp [contents, RBNode.map, RBNode.toList_node]
    simp only [rbLowerBoundFn]
    by_cases hlt : k < key v.data
    · rw [ite_eq_left hlt]
      have hrec := il hordL (some v.data)
        (fun b hb => by cases hb; exact hlt.le)
        (fun b hb w hw => by cases hb; exact hLlt w hw)
      cases hres : rbLowerBoundFn key k l (some v.data) with
      | none => rw [hres] at hrec; exact False.elim (by cases hrec.1)
      | some ans =>
        rw [hres] at hrec
        obtain ⟨hmem, hge, hmin⟩ := hrec
        refine ⟨?_, hge, ?_⟩
        · rcases hmem with h1 | h2
          · exact .inl (htoList ▸ List.mem_append_left _ h1)
          · cases h2; exact .inl (htoList ▸ List.mem_append_right _ (.head _))
        · intro w hw hkw
          rw [htoList] at hw
          rcases List.mem_append.mp hw with hwL | hwR
          · exact hmin w hwL hkw
          · have hansLeV : key ans ≤ key v.data := by
              rcases hmem with h1 | h2
              · exact (hLlt ans h1).le
              · cases h2; exact le_rfl
            rcases List.mem_cons.mp hwR with rfl | hwR'
            · exact hansLeV
            · exact hansLeV.trans (hRgt w hwR').le
    · rw [ite_eq_right hlt]
      by_cases hgt : key v.data < k
      · rw [ite_eq_left hgt]
        have hrec := ir hordR best hbestGe (fun b hb w hw =>
          hbestGt b hb w (htoList ▸ List.mem_append_right _ (.tail _ hw)))
        cases hres : rbLowerBoundFn key k r best with
        | none =>
          rw [hres] at hrec
          refine ⟨hrec.1, fun w hw => ?_⟩
          rw [htoList] at hw
          rcases List.mem_append.mp hw with hwL | hwR
          · exact (hLlt w hwL).trans hgt
          · rcases List.mem_cons.mp hwR with rfl | hwR'
            · exact hgt
            · exact hrec.2 w hwR'
        | some ans =>
          rw [hres] at hrec
          obtain ⟨hmem, hge, hmin⟩ := hrec
          refine ⟨?_, hge, ?_⟩
          · rcases hmem with h1 | h2
            · exact .inl (htoList ▸ List.mem_append_right _ (.tail _ h1))
            · exact .inr h2
          · intro w hw hkw
            rw [htoList] at hw
            rcases List.mem_append.mp hw with hwL | hwR
            · exact False.elim ((hLlt w hwL).trans hgt |>.not_ge hkw)
            · rcases List.mem_cons.mp hwR with rfl | hwR'
              · exact False.elim (hgt.not_ge hkw)
              · exact hmin w hwR' hkw
      · rw [ite_eq_right hgt]
        have heq : key v.data = k := le_antisymm (le_of_not_gt hlt) (le_of_not_gt hgt)
        refine ⟨.inl (htoList ▸ List.mem_append_right _ (.head _)), heq.ge, fun w _ hkw => heq.le.trans hkw⟩

/-- One step of `rbLowerBound12` (`rCur ≠ rNil`). -/
def rbLowerBoundStep12 {R : ℕ} (rCur rBest rKey rNil rCh rChKey rFlag rTmp : Fin R) :
    Routine R 12 :=
  let step : Script R 12 :=
    Script.seq (ops [.read rCur 1 rCh, .read rCh 0 rChKey])
      (.branch (.less rKey rChKey)
        (ops [.assignment (.copy rCh rBest), .read rCur 2 rCur])
        (.branch (.less rChKey rKey)
          (ops [.read rCur 3 rCur])
          (ops [.assignment (.copy rCh rBest), .assignment (.clear rCur)])))
  let flag : Script R 12 :=
    .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
  .seq rTmp (step.code rTmp) (flag.code rTmp)

/-- Read-only lower-bound descent directly at `F = 12`. Input: `rCur = root t`,
`rKey = .scalar k`, `rNil = .nil`. Output: `rBest = Option.elim (rbLowerBoundFn key k t none) .nil id`. -/
def rbLowerBound12 {R : ℕ} (rCur rBest rKey rNil rCh rChKey rFlag rTmp : Fin R) : Routine R 12 :=
  let init : Script R 12 :=
    .seq (assign (.clear rBest))
      (.branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag)))
  .seq rTmp (init.code rTmp)
    (.repeatWhile (.equal rFlag rNil) rTmp (rbLowerBoundStep12 rCur rBest rKey rNil rCh rChKey rFlag rTmp))

private theorem rbLowerBoundLoop_runs {R : ℕ}
    {rCur rBest rKey rNil rCh rChKey rFlag rTmp : Fin R}
    (hdist : [rCur, rBest, rKey, rNil, rCh, rChKey, rFlag, rTmp].Nodup)
    {key : Word → ℝ} {ids : Finset ℕ} {k : ℝ}
    (t : Tree) (s : PointerMachine.Store R 12) (best : Option Word)
    (hst : Stored (Barrier.projectN 8 s.heap) t)
    (href : References ids t)
    (htab : Table (Barrier.projectN 8 s.heap) ids key)
    (hcur : s.reg rCur = root t)
    (hbest : s.reg rBest = Option.elim best .nil id)
    (hkey : s.reg rKey = .scalar k)
    (hnil : s.reg rNil = .nil)
    (hflag : s.reg rFlag = if s.reg rCur = .nil then .scalar 1 else .nil) :
    ∃ u work,
      (Routine.repeatWhile (.equal rFlag rNil) rTmp
        (rbLowerBoundStep12 rCur rBest rKey rNil rCh rChKey rFlag rTmp)).Runs s u work s.size ∧
      work ≤ 22 * t.depth + 2 ∧
      u.heap = s.heap ∧
      u.reg rBest = Option.elim (rbLowerBoundFn key k t best) .nil id ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rBest → reg ≠ rCh → reg ≠ rChKey → reg ≠ rFlag →
        u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hCB, hCK, hCZ, hCCh, hCCK, hCFl, _⟩, ⟨hBK, hBZ, hBCh, hBCK, hBFl, _⟩,
    ⟨hKZ, hKCh, hKCK, hKFl, _⟩, ⟨hZCh, hZCK, hZFl, _⟩, ⟨hChCK, hChFl, _⟩, ⟨hCKFl, _⟩, _⟩ := hd
  induction t generalizing s best with
  | nil =>
    have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hcur, root]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, 1, Routine.while_done hbr, by simp [RBNode.depth], rfl, hbest, fun _ _ _ _ _ _ => rfl⟩
  | node c l v r il ir =>
    obtain ⟨read, hl, hr⟩ := stored_node (dir := false) |>.mp hst
    obtain ⟨⟨aid, haid, hvdata⟩, hrl, hrr⟩ := href
    obtain ⟨rec4, hlk4, hrec0⟩ := htab aid haid
    rw [Barrier.projectN_lookup] at read hlk4
    obtain ⟨rowN, hlkN, hprojN⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rowP, hlkP, hprojP⟩ := Option.map_eq_some_iff.mp hlk4
    have hrN1 : rowN 1 = .ptr aid := by
      have := congrFun hprojN 1
      simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row, hvdata] using this
    have hrN2 : rowN 2 = root l := by
      have := congrFun hprojN 2
      simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
    have hrN3 : rowN 3 = root r := by
      have := congrFun hprojN 3
      simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
    have hrP0 : rowP 0 = .scalar (key v.data) := by
      have := congrFun hprojP 0
      simpa [Barrier.projectRow, hvdata, hrec0] using this
    have hcurPtr : s.reg rCur = .ptr v.addr := hcur
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right (by rw [hcurPtr]; intro h; cases h)]
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    let stepSc : Script R 12 :=
      Script.seq (ops [.read rCur 1 rCh, .read rCh 0 rChKey])
        (.branch (.less rKey rChKey)
          (ops [.assignment (.copy rCh rBest), .read rCur 2 rCur])
          (.branch (.less rChKey rKey)
            (ops [.read rCur 3 rCur])
            (ops [.assignment (.copy rCh rBest), .assignment (.clear rCur)])))
    let flagSc : Script R 12 :=
      .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
    have hstepCost : stepSc.cost ≤ 14 := by simp [stepSc, ops, Script.cost]
    have hflagCost : flagSc.cost ≤ 4 := by simp [flagSc, assign, Script.cost]
    have hexecFlag : ∀ st : PointerMachine.Store R 12, st.reg rNil = .nil →
        flagSc.exec st = some (st.put rFlag (if st.reg rCur = .nil then .scalar 1 else .nil)) := fun st hn => by
      by_cases hc : st.reg rCur = .nil <;>
        simp [flagSc, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, hn, hc]
    let sPre := (s.put rCh (.ptr aid)).put rChKey (.scalar (key v.data))
    have hevPre : (ops [.read rCur 1 rCh, .read rCh 0 rChKey] : Script R 12).exec s = some sPre := by
      simp [ops, Script.exec, Atom.exec, Store.put, hcurPtr, hlkN, hrN1, hlkP, hrP0, sPre]
    have hsPreCur : sPre.reg rCur = .ptr v.addr := by
      simp [sPre, Store.put, Function.update_of_ne hCCK, Function.update_of_ne hCCh, hcurPtr]
    have hsPreCh : sPre.reg rCh = .ptr aid := by
      simp [sPre, Store.put, Function.update_of_ne hChCK]
    have hsPreKey : sPre.reg rKey = .scalar k := by
      simp [sPre, Store.put, Function.update_of_ne hKCK, Function.update_of_ne hKCh, hkey]
    have hsPreCK : sPre.reg rChKey = .scalar (key v.data) := Function.update_self ..
    by_cases hlt : k < key v.data
    · let s1 := (sPre.put rBest (.ptr aid)).put rCur (root l)
      have hev1 : stepSc.exec s = some s1 := by
        dsimp only [stepSc]
        rw [Script.exec, hevPre, Option.bind_some]
        have hcmp : (Comparison.less rKey rChKey).target sPre = some true := by
          simp [Comparison.target, hsPreKey, hsPreCK, hlt]
        rw [Script.exec, hcmp]
        have hlkPre : sPre.heap.lookup v.addr = some rowN := hlkN
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hsPreCh, hsPreCur,
          Function.update_of_ne hCB, hlkPre, hrN2, s1]
      have hs1Nil : s1.reg rNil = .nil := by
        simp [s1, sPre, Store.put, Function.update_of_ne (Ne.symm hCZ), Function.update_of_ne (Ne.symm hBZ),
          Function.update_of_ne hZCK, Function.update_of_ne hZCh, hnil]
      let s2 := s1.put rFlag (if s1.reg rCur = .nil then .scalar 1 else .nil)
      have hbody : (rbLowerBoundStep12 rCur rBest rKey rNil rCh rChKey rFlag rTmp).Runs s s2 19 s.size := by
        have r1 := (stepSc.sound rTmp hev1).1
        have r2 := (flagSc.sound rTmp (hexecFlag s1 hs1Nil)).1
        exact (Routine.seq_runs rTmp r1 r2).mono (by omega) (by change max s.size s.size ≤ s.size; omega)
      have hs2Keep : ∀ reg : Fin R, reg ≠ rCur → reg ≠ rBest → reg ≠ rCh → reg ≠ rChKey → reg ≠ rFlag →
          s2.reg reg = s.reg reg := by
        intro reg hC hB hCh hCK hFl
        simp [s2, s1, sPre, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC,
          Function.update_of_ne hB, Function.update_of_ne hCK, Function.update_of_ne hCh]
      have hs2Cur : s2.reg rCur = root l := by simp [s2, s1, Store.put, Function.update_of_ne hCFl]
      have hs2Best : s2.reg rBest = Option.elim (some v.data) .nil id := by
        simp [s2, s1, Store.put, Function.update_of_ne hBFl, Function.update_of_ne (Ne.symm hCB), hvdata]
      have hs2Flag : s2.reg rFlag = if s2.reg rCur = .nil then .scalar 1 else .nil := by
        rw [hs2Cur]; simp only [s2, Store.put, Function.update_self]; simp [s1, Store.put]
      obtain ⟨u, wT, hrunT, hwT, huHeap, huBest, huKeep⟩ :=
        il s2 (some v.data) hl hrl htab hs2Cur hs2Best
          ((hs2Keep rKey (Ne.symm hCK) (Ne.symm hBK) hKCh hKCK hKFl).trans hkey)
          ((hs2Keep rNil (Ne.symm hCZ) (Ne.symm hBZ) hZCh hZCK hZFl).trans hnil) hs2Flag
      have hloop := Routine.while_step hbrLoop hbody hrunT
      refine ⟨u, _, hloop.mono le_rfl (by change max (max s.size s.size) (max s.size s.size) ≤ s.size; omega),
        by simp only [RBNode.depth]; omega, huHeap,
        by simp only [rbLowerBoundFn, ite_eq_left hlt]; exact huBest,
        fun reg hC hB hCh hCK hFl => (huKeep reg hC hB hCh hCK hFl).trans (hs2Keep reg hC hB hCh hCK hFl)⟩
    · by_cases hgt : key v.data < k
      · let s1 := sPre.put rCur (root r)
        have hev1 : stepSc.exec s = some s1 := by
          dsimp only [stepSc]
          rw [Script.exec, hevPre, Option.bind_some]
          have hcmp1 : (Comparison.less rKey rChKey).target sPre = some false := by
            simp [Comparison.target, hsPreKey, hsPreCK, hlt]
          have hcmp2 : (Comparison.less rChKey rKey).target sPre = some true := by
            simp [Comparison.target, hsPreKey, hsPreCK, hgt]
          rw [Script.exec, hcmp1, Script.exec, hcmp2]
          have hlkPre : sPre.heap.lookup v.addr = some rowN := hlkN
          simp [ops, Script.exec, Atom.exec, Store.put, hsPreCur, hlkPre, hrN3, s1]
        have hs1Nil : s1.reg rNil = .nil := by
          simp [s1, sPre, Store.put, Function.update_of_ne (Ne.symm hCZ),
            Function.update_of_ne hZCK, Function.update_of_ne hZCh, hnil]
        let s2 := s1.put rFlag (if s1.reg rCur = .nil then .scalar 1 else .nil)
        have hbody : (rbLowerBoundStep12 rCur rBest rKey rNil rCh rChKey rFlag rTmp).Runs s s2 19 s.size := by
          have r1 := (stepSc.sound rTmp hev1).1
          have r2 := (flagSc.sound rTmp (hexecFlag s1 hs1Nil)).1
          exact (Routine.seq_runs rTmp r1 r2).mono (by omega) (by change max s.size s.size ≤ s.size; omega)
        have hs2Keep : ∀ reg : Fin R, reg ≠ rCur → reg ≠ rBest → reg ≠ rCh → reg ≠ rChKey → reg ≠ rFlag →
            s2.reg reg = s.reg reg := by
          intro reg hC _ hCh hCK hFl
          simp [s2, s1, sPre, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC,
            Function.update_of_ne hCK, Function.update_of_ne hCh]
        have hs2Cur : s2.reg rCur = root r := by simp [s2, s1, Store.put, Function.update_of_ne hCFl]
        have hs2Best : s2.reg rBest = Option.elim best .nil id := by
          simp [s2, s1, sPre, Store.put, Function.update_of_ne hBFl, Function.update_of_ne (Ne.symm hCB),
            Function.update_of_ne hBCK, Function.update_of_ne hBCh, hbest]
        have hs2Flag : s2.reg rFlag = if s2.reg rCur = .nil then .scalar 1 else .nil := by
          rw [hs2Cur]; simp only [s2, Store.put, Function.update_self]; simp [s1, Store.put]
        obtain ⟨u, wT, hrunT, hwT, huHeap, huBest, huKeep⟩ :=
          ir s2 best hr hrr htab hs2Cur hs2Best
            ((hs2Keep rKey (Ne.symm hCK) (Ne.symm hBK) hKCh hKCK hKFl).trans hkey)
            ((hs2Keep rNil (Ne.symm hCZ) (Ne.symm hBZ) hZCh hZCK hZFl).trans hnil) hs2Flag
        have hloop := Routine.while_step hbrLoop hbody hrunT
        refine ⟨u, _, hloop.mono le_rfl (by change max (max s.size s.size) (max s.size s.size) ≤ s.size; omega),
          by simp only [RBNode.depth]; omega, huHeap,
          by simp only [rbLowerBoundFn, ite_eq_right hlt, ite_eq_left hgt]; exact huBest,
          fun reg hC hB hCh hCK hFl => (huKeep reg hC hB hCh hCK hFl).trans (hs2Keep reg hC hB hCh hCK hFl)⟩
      · let s1 := (sPre.put rBest (.ptr aid)).put rCur .nil
        have hev1 : stepSc.exec s = some s1 := by
          dsimp only [stepSc]
          rw [Script.exec, hevPre, Option.bind_some]
          have hcmp1 : (Comparison.less rKey rChKey).target sPre = some false := by
            simp [Comparison.target, hsPreKey, hsPreCK, hlt]
          have hcmp2 : (Comparison.less rChKey rKey).target sPre = some false := by
            simp [Comparison.target, hsPreKey, hsPreCK, hgt]
          rw [Script.exec, hcmp1, Script.exec, hcmp2]
          simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hsPreCh, s1]
        have hs1Nil : s1.reg rNil = .nil := by
          simp [s1, sPre, Store.put, Function.update_of_ne (Ne.symm hCZ), Function.update_of_ne (Ne.symm hBZ),
            Function.update_of_ne hZCK, Function.update_of_ne hZCh, hnil]
        let s2 := s1.put rFlag (if s1.reg rCur = .nil then .scalar 1 else .nil)
        have hbody : (rbLowerBoundStep12 rCur rBest rKey rNil rCh rChKey rFlag rTmp).Runs s s2 19 s.size := by
          have r1 := (stepSc.sound rTmp hev1).1
          have r2 := (flagSc.sound rTmp (hexecFlag s1 hs1Nil)).1
          exact (Routine.seq_runs rTmp r1 r2).mono (by omega) (by change max s.size s.size ≤ s.size; omega)
        have hs2Fl1 : s2.reg rFlag = .scalar 1 := by simp [s2, s1, Store.put]
        have hs2Nil : s2.reg rNil = .nil := by simp [s2, Store.put, Function.update_of_ne hZFl, hs1Nil]
        have hbrDone : (Comparison.equal rFlag rNil).target s2 = some false := by
          simp [Comparison.target, hs2Fl1, hs2Nil]
        have hloop := Routine.while_step (reg := rTmp) hbrLoop hbody (Routine.while_done (reg := rTmp) hbrDone)
        refine ⟨s2, _, hloop.mono le_rfl (by change max (max s.size s.size) (max s.size s.size) ≤ s.size; omega),
          by simp only [RBNode.depth]; omega, rfl, ?_, ?_⟩
        · simp only [rbLowerBoundFn, ite_eq_right hlt, ite_eq_right hgt, Option.elim, id]
          simp [s2, s1, Store.put, Function.update_of_ne hBFl, Function.update_of_ne (Ne.symm hCB), hvdata]
        · intro reg hC hB hCh hCK hFl
          simp [s2, s1, sPre, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC,
            Function.update_of_ne hB, Function.update_of_ne hCK, Function.update_of_ne hCh]

theorem rbLowerBound12_runs {R : ℕ}
    {rCur rBest rKey rNil rCh rChKey rFlag rTmp : Fin R}
    (hdist : [rCur, rBest, rKey, rNil, rCh, rChKey, rFlag, rTmp].Nodup)
    {key : Word → ℝ} {ids : Finset ℕ} {k : ℝ}
    (t : Tree) (s : PointerMachine.Store R 12)
    (hst : Stored (Barrier.projectN 8 s.heap) t)
    (href : References ids t)
    (htab : Table (Barrier.projectN 8 s.heap) ids key)
    (hcur : s.reg rCur = root t)
    (hkey : s.reg rKey = .scalar k)
    (hnil : s.reg rNil = .nil) :
    ∃ u work,
      (rbLowerBound12 rCur rBest rKey rNil rCh rChKey rFlag rTmp).Runs s u work s.size ∧
      work ≤ 22 * t.depth + 8 ∧
      u.heap = s.heap ∧
      u.reg rBest = Option.elim (rbLowerBoundFn key k t none) .nil id ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rBest → reg ≠ rCh → reg ≠ rChKey → reg ≠ rFlag →
        u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hCB, _, hCZ, _, _, hCFl, _⟩, ⟨hBK, hBZ, _, _, hBFl, _⟩, ⟨_, _, _, hKFl, _⟩, ⟨_, _, hZFl, _⟩, _⟩ := hd
  let init : Script R 12 :=
    .seq (assign (.clear rBest))
      (.branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag)))
  let s1 := (s.put rBest .nil).put rFlag (if s.reg rCur = .nil then .scalar 1 else .nil)
  have hev1 : init.exec s = some s1 := by
    by_cases hc : s.reg rCur = .nil <;>
      simp [init, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, Store.put,
        Function.update_of_ne hCB, Function.update_of_ne (Ne.symm hBZ), hnil, hc, s1]
  have step1 := (init.sound rTmp hev1).1
  have hcost1 : init.cost ≤ 5 := by simp [init, assign, Script.cost]
  have hs1Cur : s1.reg rCur = root t := by
    simp [s1, Store.put, Function.update_of_ne hCFl, Function.update_of_ne hCB, hcur]
  have hs1Best : s1.reg rBest = .nil := by simp [s1, Store.put, Function.update_of_ne hBFl]
  have hs1Key : s1.reg rKey = .scalar k := by
    simp [s1, Store.put, Function.update_of_ne hKFl, Function.update_of_ne (Ne.symm hBK), hkey]
  have hs1Nil : s1.reg rNil = .nil := by
    simp [s1, Store.put, Function.update_of_ne hZFl, Function.update_of_ne (Ne.symm hBZ), hnil]
  have hs1Flag : s1.reg rFlag = if s1.reg rCur = .nil then .scalar 1 else .nil := by
    rw [hs1Cur, ← hcur]; simp [s1, Store.put]
  obtain ⟨u, wL, hrunL, hwL, huHeap, huBest, huKeep⟩ :=
    rbLowerBoundLoop_runs hdist t s1 none hst href htab hs1Cur hs1Best hs1Key hs1Nil hs1Flag
  have hfull : (rbLowerBound12 rCur rBest rKey rNil rCh rChKey rFlag rTmp).Runs s u _ _ :=
    Routine.seq_runs rTmp step1 hrunL
  refine ⟨u, _, hfull.mono le_rfl (by change max s.size s.size ≤ s.size; omega), by omega, huHeap, huBest,
    fun reg hC hB hCh hCK hFl => ?_⟩
  rw [huKeep reg hC hB hCh hCK hFl]
  simp [s1, Store.put, Function.update_of_ne hFl, Function.update_of_ne hB]

end LowerBound

/-! ### 5. Zero-Allocation Hardware-`.release` Tree Reclamation (`freeRBTree12`) -/

section FreeRB

/-- Strictly decreasing termination metric for right-rotation spine flattening. -/
def rbFreeMetric : Tree → ℕ
  | .nil => 0
  | .node _ l _ r => 2 * l.size + 1 + rbFreeMetric r

theorem rbFreeMetric_le (t : Tree) : rbFreeMetric t ≤ 2 * t.size := by
  induction t with
  | nil => simp [rbFreeMetric, RBNode.size]
  | node _ l _ r _ ir => simp only [rbFreeMetric, RBNode.size]; omega

/-- Single hardware `.release` of `rCur`. -/
def releaseReg12 {R : ℕ} (rCur : Fin R) : Routine R 12 :=
  ⟨2, 0, fun i => if i = 0 then .release rCur 1 else .halt⟩

theorem releaseReg12_runs {R : ℕ} (rCur : Fin R) (s : PointerMachine.Store R 12)
    {a : ℕ} (hcur : s.reg rCur = .ptr a) (hmem : a ∈ s.heap) :
    (releaseReg12 rCur).Runs s ⟨s.reg, s.heap.erase a⟩ 1 s.size := by
  let z : PointerMachine.Store R 12 := ⟨s.reg, s.heap.erase a⟩
  have hstep : (releaseReg12 rCur).machine.step
      ((releaseReg12 rCur).state (releaseReg12 rCur).first s) =
      some ((releaseReg12 rCur).state (1 : Fin 2) z) := by
    simp [releaseReg12, Routine.machine, Routine.state, PointerMachine.step, hcur, hmem, z]
  have hsz : z.size ≤ s.size := by
    change (s.heap.erase a).keys.card ≤ s.heap.keys.card
    rw [Finmap.keys_erase]; exact Finset.card_erase_le
  exact ⟨(1 : Fin 2), rfl, (Trace.step hstep (.refl _)).weaken le_rfl (max_le le_rfl hsz)⟩

/-- One step of `freeRBTree12`: if `rCur[2] ≠ nil` right-rotate in place;
otherwise save `rR := rCur[3]`, hardware-`.release rCur`, and set `rCur := rR`. -/
def freeRBStep12 {R : ℕ} (rCur rL rLR rR rNil rFlag rTmp : Fin R) : Routine R 12 :=
  let loadL : Script R 12 := ops [.read rCur 2 rL]
  let rotR : Script R 12 := ops [.read rL 3 rLR, .write rCur 2 rLR, .write rL 3 rCur, .assignment (.copy rL rCur)]
  let popR : Routine R 12 :=
    .seq rTmp ((ops [.read rCur 3 rR] : Script R 12).code rTmp)
      (.seq rTmp (releaseReg12 rCur)
        ((assign (.copy rR rCur) : Script R 12).code rTmp))
  let flag : Script R 12 :=
    .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
  .seq rTmp (loadL.code rTmp)
    (.seq rTmp (.branch (.equal rL rNil) popR (rotR.code rTmp))
      (flag.code rTmp))

/-- Zero-allocation hardware-`.release` reclamation of an entire `TreeMachine.Tree`
stored in `rbRows : Rows 12`. Input: `rCur = root t`, `rNil = .nil`.
Reclaims 100% of `rbRows` (`t.heap = frame`). -/
def freeRBTree12 {R : ℕ} (rCur rL rLR rR rNil rFlag rTmp : Fin R) : Routine R 12 :=
  let init : Script R 12 :=
    .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
  .seq rTmp (init.code rTmp)
    (.repeatWhile (.equal rFlag rNil) rTmp (freeRBStep12 rCur rL rLR rR rNil rFlag rTmp))

private theorem projectRow_update_left {row : Fin 12 → Word} {c l v r l'}
    (h : Barrier.projectRow 8 row = orientedRow false c l v r) :
    Barrier.projectRow 8 (Function.update row 2 (root l')) = record c l' v r := by
  funext j
  have h0 : row 0 = colorWord c := by
    have := congrFun h 0; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have h1 : row 1 = v.data := by
    have := congrFun h 1; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have h3 : row 3 = root r := by
    have := congrFun h 3; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  fin_cases j <;> simp [Barrier.projectRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row, h0, h1, h3]

private theorem projectRow_update_right {row : Fin 12 → Word} {c l v r r'}
    (h : Barrier.projectRow 8 row = orientedRow false c l v r) :
    Barrier.projectRow 8 (Function.update row 3 (root r')) = record c l v r' := by
  funext j
  have h0 : row 0 = colorWord c := by
    have := congrFun h 0; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have h1 : row 1 = v.data := by
    have := congrFun h 1; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have h2 : row 2 = root l := by
    have := congrFun h 2; simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  fin_cases j <;> simp [Barrier.projectRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row, h0, h1, h2]

private theorem freeRBStep12_runs {R : ℕ}
    {rCur rL rLR rR rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rL, rLR, rR, rNil, rFlag, rTmp].Nodup)
    (cy : RBColor) (l : Tree) (y : Entry) (d : Tree)
    (s : PointerMachine.Store R 12) (rbRows frame : Rows 12)
    (hheap : s.heap = rbRows ∪ frame) (hdis : rbRows.Disjoint frame)
    (hkeys : rbRows.keys = names (.node cy l y d))
    (hst : Stored (Barrier.projectN 8 rbRows) (.node cy l y d))
    (hsep : Separate (.node cy l y d))
    (hcur : s.reg rCur = root (.node cy l y d))
    (hnil : s.reg rNil = .nil) :
    ∃ s' rb' t',
      (freeRBStep12 rCur rL rLR rR rNil rFlag rTmp).Runs s s' 20 s.size ∧
      s'.size ≤ s.size ∧
      rbFreeMetric t' + 1 = rbFreeMetric (.node cy l y d) ∧
      s'.heap = rb' ∪ frame ∧ rb'.Disjoint frame ∧
      rb'.keys = names t' ∧
      Stored (Barrier.projectN 8 rb') t' ∧ Separate t' ∧
      s'.reg rCur = root t' ∧ s'.reg rNil = .nil ∧
      s'.reg rFlag = (if s'.reg rCur = .nil then .scalar 1 else .nil) ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rL → reg ≠ rLR → reg ≠ rR → reg ≠ rFlag →
        s'.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hCL, hCLR, hCR, hCZ, hCFl, _⟩, ⟨hLLR, hLR, hLZ, hLFl, _⟩,
    ⟨hLRR, hLRZ, hLRFl, _⟩, ⟨hRZ, hRFl, _⟩, ⟨hZFl, _⟩, _⟩ := hd
  let loadL : Script R 12 := ops [.read rCur 2 rL]
  let rotR : Script R 12 := ops [.read rL 3 rLR, .write rCur 2 rLR, .write rL 3 rCur, .assignment (.copy rL rCur)]
  let flagSc : Script R 12 :=
    .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
  have hloadCost : loadL.cost ≤ 2 := by simp [loadL, ops, Script.cost]
  have hrotCost : rotR.cost ≤ 8 := by simp [rotR, ops, Script.cost]
  have hflagCost : flagSc.cost ≤ 4 := by simp [flagSc, assign, Script.cost]
  have hexecFlag : ∀ st : PointerMachine.Store R 12, st.reg rNil = .nil →
      flagSc.exec st = some (st.put rFlag (if st.reg rCur = .nil then .scalar 1 else .nil)) := fun st hn => by
    by_cases hc : st.reg rCur = .nil <;>
      simp [flagSc, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, hn, hc]
  obtain ⟨readY, hstL, hstD⟩ := stored_node (dir := false) |>.mp hst
  obtain ⟨hyL, hyD, hdisLD, hsepL, hsepD⟩ := hsep
  rw [Barrier.projectN_lookup] at readY
  obtain ⟨rowY, hlkYRb, hprojY⟩ := Option.map_eq_some_iff.mp readY
  have hyMemRb : y.addr ∈ rbRows := Finmap.mem_of_lookup_eq_some hlkYRb
  have hlkYS : s.heap.lookup y.addr = some rowY := by rw [hheap, Finmap.lookup_union_left hyMemRb, hlkYRb]
  have hrY2 : rowY 2 = root l := by
    have := congrFun hprojY 2
    simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have hrY3 : rowY 3 = root d := by
    have := congrFun hprojY 3
    simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
  have hcurPtr : s.reg rCur = .ptr y.addr := hcur
  let s1 := s.put rL (root l)
  have ev1 : loadL.exec s = some s1 := by
    simp [loadL, ops, Script.exec, Atom.exec, hcurPtr, hlkYS, hrY2, s1]
  have step1 := (loadL.sound rTmp ev1).1
  have hs1Cur : s1.reg rCur = .ptr y.addr := by simp [s1, Store.put, Function.update_of_ne hCL, hcurPtr]
  have hs1Nil : s1.reg rNil = .nil := by simp [s1, Store.put, Function.update_of_ne (Ne.symm hLZ), hnil]
  cases l with
  | nil =>
    have hbrPop : (Comparison.equal rL rNil).target s1 = some true := by
      simp [Comparison.target, s1, Store.put, root, Function.update_of_ne (Ne.symm hLZ), hnil]
    let s2 := s1.put rR (root d)
    have ev2 : (ops [.read rCur 3 rR] : Script R 12).exec s1 = some s2 := by
      have hlk1 : s1.heap.lookup y.addr = some rowY := hlkYS
      simp [ops, Script.exec, Atom.exec, hs1Cur, hlk1, hrY3, s2]
    have step2a := ((ops [.read rCur 3 rR] : Script R 12).sound rTmp ev2).1
    have hs2Cur : s2.reg rCur = .ptr y.addr := by
      simp [s2, Store.put, Function.update_of_ne hCR, hs1Cur]
    have hyMemS2 : y.addr ∈ s2.heap := Finmap.mem_of_lookup_eq_some hlkYS
    let s3 : PointerMachine.Store R 12 := ⟨s2.reg, s2.heap.erase y.addr⟩
    have step2b := releaseReg12_runs rCur s2 hs2Cur hyMemS2
    let s4 := s3.put rCur (root d)
    have ev2c : (assign (.copy rR rCur) : Script R 12).exec s3 = some s4 := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, s3, s2, Store.put, s4]
    have step2c := ((assign (.copy rR rCur) : Script R 12).sound rTmp ev2c).1
    have hszS3 : s3.size ≤ s.size := by
      change (s.heap.erase y.addr).keys.card ≤ s.heap.keys.card
      rw [Finmap.keys_erase]; exact Finset.card_erase_le
    have step2 : (Routine.branch (.equal rL rNil)
        (.seq rTmp ((ops [.read rCur 3 rR] : Script R 12).code rTmp)
          (.seq rTmp (releaseReg12 rCur) ((assign (.copy rR rCur) : Script R 12).code rTmp)))
        (rotR.code rTmp)).Runs s1 s4 10 s.size := by
      have hpop := Routine.seq_runs rTmp step2a (Routine.seq_runs rTmp step2b step2c)
      have hbr := Routine.branch_runs (Q := rotR.code rTmp) hbrPop hpop
      exact hbr.mono (by simp [ops, assign, Script.cost]) (by change max s.size (max s.size (max s.size s3.size)) ≤ s.size; omega)
    have hs4Nil : s4.reg rNil = .nil := by
      simp [s4, s3, s2, Store.put, Function.update_of_ne (Ne.symm hCZ), Function.update_of_ne (Ne.symm hRZ), hs1Nil]
    let s5 := s4.put rFlag (if s4.reg rCur = .nil then .scalar 1 else .nil)
    have step3 := (flagSc.sound rTmp (hexecFlag s4 hs4Nil)).1
    have hbody : (freeRBStep12 rCur rL rLR rR rNil rFlag rTmp).Runs s s5 20 s.size := by
      have hseq := Routine.seq_runs rTmp step1 (Routine.seq_runs rTmp step2 step3)
      exact hseq.mono (by omega) (by change max s.size (max s.size s3.size) ≤ s.size; omega)
    let rb' := rbRows.erase y.addr
    have hyNotF : y.addr ∉ frame := fun m => hdis y.addr hyMemRb m
    have hs5Heap : s5.heap = rb' ∪ frame := by
      change s.heap.erase y.addr = rbRows.erase y.addr ∪ frame
      rw [hheap]; apply Finmap.ext_lookup; intro i
      by_cases hi : i = y.addr
      · subst hi
        have h1 : y.addr ∉ rbRows.erase y.addr := fun m => (Finmap.mem_erase.mp m).1 rfl
        rw [Finmap.lookup_erase, Finmap.lookup_union_right h1, Finmap.lookup_eq_none.mpr hyNotF]
      · rw [Finmap.lookup_erase_ne hi]
        by_cases hmr : i ∈ rbRows
        · rw [Finmap.lookup_union_left hmr,
              Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨hi, hmr⟩), Finmap.lookup_erase_ne hi]
        · have hnm : i ∉ rbRows.erase y.addr := fun m => hmr (Finmap.mem_erase.mp m).2
          rw [Finmap.lookup_union_right hmr, Finmap.lookup_union_right hnm]
    have hdis' : rb'.Disjoint frame := fun i h1 h2 => hdis i (Finmap.mem_erase.mp h1).2 h2
    have hkeys' : rb'.keys = names d := by
      rw [Finmap.keys_erase, hkeys]; ext i; simp [names, hyD]
    have hstD' : Stored (Barrier.projectN 8 rb') d := hstD.mono fun i hi => by
      have hne : i ≠ y.addr := fun eq => hyD (eq ▸ hi)
      simp [Barrier.projectN_lookup, rb', Finmap.lookup_erase_ne hne]
    have hs5Cur : s5.reg rCur = root d := by simp [s5, s4, Store.put, Function.update_of_ne hCFl]
    have hs5Nil : s5.reg rNil = .nil := by simp [s5, Store.put, Function.update_of_ne hZFl, hs4Nil]
    have hs5Flag : s5.reg rFlag = if s5.reg rCur = .nil then .scalar 1 else .nil := by
      rw [hs5Cur]; simp only [s5, Store.put, Function.update_self]; simp [s4, Store.put]
    refine ⟨s5, rb', d, hbody, hszS3, by simp [rbFreeMetric, RBNode.size]; omega,
      hs5Heap, hdis', hkeys', hstD', hsepD, hs5Cur, hs5Nil, hs5Flag, ?_⟩
    intro reg hC hL _ hR hFl
    simp [s5, s4, s3, s2, s1, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC,
      Function.update_of_ne hR, Function.update_of_ne hL]
  | node cx a x b =>
    obtain ⟨readX, hstA, hstB⟩ := stored_node (dir := false) |>.mp hstL
    obtain ⟨hxA, hxB, hdisAB, hsepA, hsepB⟩ := hsepL
    rw [Barrier.projectN_lookup] at readX
    obtain ⟨rowX, hlkXRb, hprojX⟩ := Option.map_eq_some_iff.mp readX
    have hxMemRb : x.addr ∈ rbRows := Finmap.mem_of_lookup_eq_some hlkXRb
    have hlkXS : s.heap.lookup x.addr = some rowX := by rw [hheap, Finmap.lookup_union_left hxMemRb, hlkXRb]
    have hrX3 : rowX 3 = root b := by
      have := congrFun hprojX 3
      simpa [Barrier.projectRow, orientedRow, record, IntervalTree.BTree.Addressed.DirectoryMachine.row] using this
    have hxy : y.addr ≠ x.addr := fun eq => hyL (by simp [names, eq])
    have hbrRot : (Comparison.equal rL rNil).target s1 = some false := by
      simp [Comparison.target, s1, Store.put, root, Function.update_of_ne (Ne.symm hLZ), hnil]
    let rowY' := Function.update rowY 2 (root b)
    let rowX' := Function.update rowX 3 (.ptr y.addr)
    let h1 := s.heap.insert y.addr rowY'
    let h2 := h1.insert x.addr rowX'
    let s2 : PointerMachine.Store R 12 := ⟨Function.update (Function.update s1.reg rLR (root b)) rCur (.ptr x.addr), h2⟩
    have hlkXH1 : h1.lookup x.addr = some rowX := (Finmap.lookup_insert_of_ne _ hxy.symm).trans hlkXS
    have evRot : rotR.exec s1 = some s2 := by
      have hs1L : s1.reg rL = .ptr x.addr := Function.update_self ..
      have hs1H : s1.heap = s.heap := rfl
      simp [rotR, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1L, hs1Cur,
        Function.update_of_ne hLLR, Function.update_of_ne hCLR,
        hlkXS, hrX3, hlkYS, Finmap.lookup_insert_of_ne _ hxy.symm, hs1H, h1, h2, rowY', rowX', s2]
    have step2a := (rotR.sound rTmp evRot).1
    have step2 : (Routine.branch (.equal rL rNil)
        (.seq rTmp ((ops [.read rCur 3 rR] : Script R 12).code rTmp)
          (.seq rTmp (releaseReg12 rCur) ((assign (.copy rR rCur) : Script R 12).code rTmp)))
        (rotR.code rTmp)).Runs s1 s2 10 s.size := by
      exact (Routine.branch_runs hbrRot step2a).mono (by omega) (by change max s.size s.size ≤ s.size; omega)
    have hs2Nil : s2.reg rNil = .nil := by
      simp [s2, s1, Store.put, Function.update_of_ne (Ne.symm hCZ), Function.update_of_ne (Ne.symm hLRZ),
        Function.update_of_ne (Ne.symm hLZ), hnil]
    let s3 := s2.put rFlag (if s2.reg rCur = .nil then .scalar 1 else .nil)
    have step3 := (flagSc.sound rTmp (hexecFlag s2 hs2Nil)).1
    have hsz2 : s2.size = s.size := by
      have hk1 : h1.keys = s.heap.keys := by
        ext i; simp [h1, Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_of_lookup_eq_some hlkYS
      have hk2 : h2.keys = h1.keys := by
        ext i; simp [h2, Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_of_lookup_eq_some hlkXH1
      change h2.keys.card = s.heap.keys.card; rw [hk2, hk1]
    have hbody : (freeRBStep12 rCur rL rLR rR rNil rFlag rTmp).Runs s s3 20 s.size := by
      have hseq := Routine.seq_runs rTmp step1 (Routine.seq_runs rTmp step2 step3)
      exact hseq.mono (by omega) (by omega)
    let rb' := (rbRows.insert y.addr rowY').insert x.addr rowX'
    have hyNotF : y.addr ∉ frame := fun m => hdis y.addr hyMemRb m
    have hxNotF : x.addr ∉ frame := fun m => hdis x.addr hxMemRb m
    have hs3Heap : s3.heap = rb' ∪ frame := by
      change (s.heap.insert y.addr rowY').insert x.addr rowX' = _
      rw [hheap, rows_insert_union hyNotF, rows_insert_union hxNotF]
    have hdis' : rb'.Disjoint frame :=
      rows_disjoint_insert_left (rows_disjoint_insert_left hdis hyNotF) hxNotF
    let t' : Tree := .node cx a x (.node cy b y d)
    have hkeys' : rb'.keys = names t' := by
      have h1k : (rbRows.insert y.addr rowY').keys = rbRows.keys := by
        ext i; simp [Finmap.mem_keys]; intro eq; subst eq; exact hyMemRb
      have h2k : rb'.keys = (rbRows.insert y.addr rowY').keys := by
        ext i; simp [rb', Finmap.mem_keys]; intro eq; subst eq; exact .inr hxMemRb
      rw [h2k, h1k, hkeys]
      exact (rotate_names (dir := false) (cx := cx) (cy := cy) (a := a) (x := x) (b := b) (y := y) (d := d)).symm
    have hprojY' : Barrier.projectRow 8 rowY' = record cy b y d := projectRow_update_left (l' := b) hprojY
    have hprojX' : Barrier.projectRow 8 rowX' = record cx a x (.node cy b y d) :=
      projectRow_update_right (r' := .node cy b y d) hprojX
    have hfixed : ∀ i, i ≠ x.addr → i ≠ y.addr →
        (Barrier.projectN 8 rb').lookup i = (Barrier.projectN 8 rbRows).lookup i := fun i nx ny => by
      simp [Barrier.projectN_lookup, rb', Finmap.lookup_insert_of_ne _ nx, Finmap.lookup_insert_of_ne _ ny]
    have hyA : y.addr ∉ names a := fun m => hyL (by simp [names, m])
    have hyB : y.addr ∉ names b := fun m => hyL (by simp [names, m])
    have hxD : x.addr ∉ names d := fun m => Finset.disjoint_left.mp hdisLD (by simp [names]) m
    have hst' : Stored (Barrier.projectN 8 rb') t' := by
      refine .node (by simp [Barrier.projectN_lookup, rb', hprojX'])
        (hstA.mono fun i hi => hfixed i (fun e => hxA (e ▸ hi)) (fun e => hyA (e ▸ hi))) ?_
      refine .node (by simp [Barrier.projectN_lookup, rb', Finmap.lookup_insert_of_ne _ hxy, hprojY'])
        (hstB.mono fun i hi => hfixed i (fun e => hxB (e ▸ hi)) (fun e => hyB (e ▸ hi)))
        (hstD.mono fun i hi => hfixed i (fun e => hxD (e ▸ hi)) (fun e => hyD (e ▸ hi)))
    have hsep' : Separate t' :=
      rotate_separate (dir := false) (cx := cx) (cy := cy) (a := a) (x := x) (b := b) (y := y) (d := d)
        ⟨hyL, hyD, hdisLD, ⟨hxA, hxB, hdisAB, hsepA, hsepB⟩, hsepD⟩
    have hs3Cur : s3.reg rCur = root t' := by simp [s3, s2, Store.put, Function.update_of_ne hCFl, t', root]
    have hs3Nil : s3.reg rNil = .nil := by simp [s3, Store.put, Function.update_of_ne hZFl, hs2Nil]
    have hs3Flag : s3.reg rFlag = if s3.reg rCur = .nil then .scalar 1 else .nil := by
      rw [hs3Cur]; simp only [s3, Store.put, Function.update_self]; simp [s2, t', root]
    refine ⟨s3, rb', t', hbody, hsz2.le, by simp [t', rbFreeMetric, RBNode.size]; omega,
      hs3Heap, hdis', hkeys', hst', hsep', hs3Cur, hs3Nil, hs3Flag, ?_⟩
    intro reg hC hL hLR _ hFl
    simp [s3, s2, s1, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC,
      Function.update_of_ne hLR, Function.update_of_ne hL]

private theorem freeRBLoop_runs {R : ℕ}
    {rCur rL rLR rR rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rL, rLR, rR, rNil, rFlag, rTmp].Nodup)
    (n : ℕ) :
    ∀ (t : Tree) (s : PointerMachine.Store R 12) (rbRows frame : Rows 12),
      rbFreeMetric t ≤ n →
      s.heap = rbRows ∪ frame → rbRows.Disjoint frame →
      rbRows.keys = names t →
      Stored (Barrier.projectN 8 rbRows) t →
      Separate t →
      s.reg rCur = root t →
      s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rCur = .nil then .scalar 1 else .nil) →
      ∃ u work,
        (Routine.repeatWhile (.equal rFlag rNil) rTmp
          (freeRBStep12 rCur rL rLR rR rNil rFlag rTmp)).Runs s u work s.size ∧
        work ≤ 24 * rbFreeMetric t + 2 ∧
        u.heap = frame ∧
        (∀ reg : Fin R, reg ≠ rCur → reg ≠ rL → reg ≠ rLR → reg ≠ rR → reg ≠ rFlag →
          u.reg reg = s.reg reg) := by
  induction n with
  | zero =>
    intro t s rbRows frame hmet hheap _ hkeys _ _ hcur hnil hflag
    cases t with
    | nil =>
      have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hcur, root]
      have hbr : (Comparison.equal rFlag rNil).target s = some false := by
        simp [Comparison.target, hfl1, hnil]
      have hrbEmp : rbRows = ∅ := finmap_eq_empty_of_keys (by simpa [names] using hkeys)
      exact ⟨s, 1, Routine.while_done hbr, by omega, by simp [hheap, hrbEmp], fun _ _ _ _ _ _ => rfl⟩
    | node _ l _ r => simp [rbFreeMetric] at hmet
  | succ n ih =>
    intro t s rbRows frame hmet hheap hdis hkeys hst hsep hcur hnil hflag
    cases t with
    | nil =>
      have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hcur, root]
      have hbr : (Comparison.equal rFlag rNil).target s = some false := by
        simp [Comparison.target, hfl1, hnil]
      have hrbEmp : rbRows = ∅ := finmap_eq_empty_of_keys (by simpa [names] using hkeys)
      exact ⟨s, 1, Routine.while_done hbr, by omega, by simp [hheap, hrbEmp], fun _ _ _ _ _ _ => rfl⟩
    | node cy l y d =>
      have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right (by rw [hcur]; intro h; cases h)]
      have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
        simp [Comparison.target, hfl0, hnil]
      obtain ⟨s', rb', t', hbody, hs'Sz, hdrop, hs'Heap, hdis', hkeys', hst', hsep', hs'Cur, hs'Nil, hs'Flag, hs'Keep⟩ :=
        freeRBStep12_runs hdist cy l y d s rbRows frame hheap hdis hkeys hst hsep hcur hnil
      obtain ⟨u, wT, hrunT, hwT, huHeap, huKeep⟩ :=
        ih t' s' rb' frame (by omega) hs'Heap hdis' hkeys' hst' hsep' hs'Cur hs'Nil hs'Flag
      have hloop := Routine.while_step hbrLoop hbody hrunT
      refine ⟨u, _, hloop.mono le_rfl (by omega),
        by omega, huHeap,
        fun reg hC hL hLR hR hFl => (huKeep reg hC hL hLR hR hFl).trans (hs'Keep reg hC hL hLR hR hFl)⟩

theorem freeRBTree12_runs {R : ℕ}
    {rCur rL rLR rR rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rL, rLR, rR, rNil, rFlag, rTmp].Nodup)
    (t : Tree) (s : PointerMachine.Store R 12) {rbRows frame : Rows 12}
    (hheap : s.heap = rbRows ∪ frame) (hdis : rbRows.Disjoint frame)
    (hkeys : rbRows.keys = names t)
    (hst : Stored (Barrier.projectN 8 rbRows) t) (hsep : Separate t)
    (hcur : s.reg rCur = root t) (hnil : s.reg rNil = .nil) :
    ∃ u work,
      (freeRBTree12 rCur rL rLR rR rNil rFlag rTmp).Runs s u work s.size ∧
      work ≤ 48 * t.size + 8 ∧
      u.heap = frame ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rL → reg ≠ rLR → reg ≠ rR → reg ≠ rFlag →
        u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, hCFl, _⟩, _, _, _, ⟨hZFl, _⟩, _⟩ := hd
  let init : Script R 12 :=
    .branch (.equal rCur rNil) (assign (.constant 1 rFlag)) (assign (.clear rFlag))
  let s1 := s.put rFlag (if s.reg rCur = .nil then .scalar 1 else .nil)
  have hev1 : init.exec s = some s1 := by
    by_cases hc : s.reg rCur = .nil <;>
      simp [init, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, hnil, hc, s1]
  have step1 := (init.sound rTmp hev1).1
  have hcost1 : init.cost ≤ 4 := by simp [init, assign, Script.cost]
  have hs1Cur : s1.reg rCur = root t := by simp [s1, Store.put, Function.update_of_ne hCFl, hcur]
  have hs1Nil : s1.reg rNil = .nil := by simp [s1, Store.put, Function.update_of_ne hZFl, hnil]
  have hs1Flag : s1.reg rFlag = if s1.reg rCur = .nil then .scalar 1 else .nil := by
    rw [hs1Cur, ← hcur]; simp [s1, Store.put]
  obtain ⟨u, wL, hrunL, hwL, huHeap, huKeep⟩ :=
    freeRBLoop_runs hdist (rbFreeMetric t) t s1 rbRows frame le_rfl hheap hdis hkeys hst hsep hs1Cur hs1Nil hs1Flag
  have hfull : (freeRBTree12 rCur rL rLR rR rNil rFlag rTmp).Runs s u _ _ :=
    Routine.seq_runs rTmp step1 hrunL
  have hm := rbFreeMetric_le t
  refine ⟨u, _, hfull.mono le_rfl (by change max s.size s.size ≤ s.size; omega), by omega, huHeap,
    fun reg hC hL hLR hR hFl => (huKeep reg hC hL hLR hR hFl).trans (Function.update_of_ne hFl ..)⟩

end FreeRB

end DCH.Unified.Bootstrap.PrimaryRBTree
