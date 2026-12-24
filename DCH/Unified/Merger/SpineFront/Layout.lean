module
public import DCH.Unified.Merger.SpineFront.Witness
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath
variable {x y : Data} {I : Inputs} {u : Name} {p : Point} {root : ℕ} {h g : Heap}

/-- The old layout must describe the actual heap at the entry root. -/
structure Layout (x : Data) (root : ℕ) (I : Inputs) (u : Name) (h : Heap) : Prop where
  physical : ∃ base g tab, LiveGraph x root base g tab ∧ SpineOverlay x g h
  logical : Logical x I ∅ u
  header : h.lookup root = some (headerRow x)

private theorem walk {cs : List Cut} (mask : SpineCore.Mask g h (schedule x))
    (path : SpineCore.Path g .cut (cs.map cutEntry)) : Walk h 2 (cs.map Cut.addr) := by
  induction cs with
  | nil => constructor
  | cons c cs ih =>
    obtain ⟨⟨⟨row,lk,tail,_⟩,_⟩,more⟩ := path
    obtain ⟨q,rd,eq⟩ := mask.read lk
    refine ⟨⟨q,rd,(eq 2 (by decide)).trans ?_⟩,ih more⟩
    simpa [Phase.link,SpineCore.head,cutEntry,Function.comp_def] using tail

private theorem unique {l r : List ℕ} (a : Walk h 2 l) (b : Walk h 2 r)
    (eq : front l = front r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      obtain rfl := Word.ptr.inj (show Word.ptr i = .ptr j from eq)
      obtain ⟨q,m,v⟩ := a.1
      obtain ⟨z,n,w⟩ := b.1
      obtain rfl := Option.some.inj (m.symm.trans n)
      exact congrArg (i :: ·) (ih a.2 b.2 (v.symm.trans w))

theorem Layout.cuts (a : Layout x root I u h) (b : Layout y root I u h) :
    (x.cuts true).map Cut.addr = (y.cuts true).map Cut.addr := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨_,_,_,live',ov'⟩ := b.physical
  exact unique (walk ov.toMask (paths live true .cut)) (walk ov'.toMask (paths live' true .cut))
    (congrFun (Option.some.inj (a.header.symm.trans b.header)) 7)

private theorem stored_cut {d : Bool} {c : Cut} (a : Layout x root I u h)
    (mc : c ∈ x.cuts d) :
    ∃ row, h.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
      row 1 = .ptr c.right.cache ∧
      (∃ l, h.lookup c.left.cache = some l ∧ ∀ j : Fin 10, j.val < 3 → l j = cutPointRow c.left.point j) ∧
      (∃ r, h.lookup c.right.cache = some r ∧ ∀ j : Fin 10, j.val < 3 → r j = cutPointRow c.right.point j) := by
  obtain ⟨_,g,_,live,ov⟩ := a.physical
  have lift {i row} (lk : g.lookup i = some row) := ov.read (i:=i) lk
  obtain ⟨l,r⟩ := live.cut_points mc
  obtain ⟨_,_,eq⟩ := live_cut_row live (show Split _ _ ∅ from
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩) mc
  obtain ⟨_,lk,keep⟩ := ov.read eq
  exact ⟨_,lk,(keep 0 (by decide)).trans rfl,(keep 1 (by decide)).trans rfl,
    ⟨_,(lift l).choose_spec.1,fun j m => (lift l).choose_spec.2 j (by omega)⟩,
    ⟨_,(lift r).choose_spec.1,fun j m => (lift r).choose_spec.2 j (by omega)⟩⟩

theorem Layout.chords (a : Layout x root I u h) (b : Layout y root I u h)
    (fixed : Chords x true) : Chords y true := by
  intro c mc
  have m := List.mem_map_of_mem (f:=Cut.addr) mc
  rw [←a.cuts b] at m
  obtain ⟨z,mz,addr⟩ := List.mem_map.mp m
  obtain ⟨q,lk,l,r,⟨l₀,ll,lv⟩,⟨r₀,rl,rv⟩⟩ := stored_cut a mz
  obtain ⟨q',lk',l',r',⟨l₁,ll',lv'⟩,⟨r₁,rl',rv'⟩⟩ := stored_cut b mc
  rw [addr] at lk
  have eq := Option.some.inj (lk.symm.trans lk')
  have lc := Word.ptr.inj (l.symm.trans ((congrFun eq 0).trans l'))
  have rc := Word.ptr.inj (r.symm.trans ((congrFun eq 1).trans r'))
  rw [lc] at ll
  rw [rc] at rl
  have eqL := Option.some.inj (ll.symm.trans ll')
  have eqR := Option.some.inj (rl.symm.trans rl')
  have tagged {p q : TaggedPoint} (same : ∀ j : Fin 10, j.val < 3 → cutPointRow p j = cutPointRow q j) :
      p = q := by
    cases p
    cases q
    have fst := Word.scalar.inj (same 0 (by decide))
    have snd := Word.scalar.inj (same 1 (by decide))
    have tag := Tag.code_injective (Nat.cast_injective (R:=ℝ) (Word.scalar.inj (same 2 (by decide))))
    congr
    exact Prod.ext fst snd
  have L := tagged fun j hj => (lv j hj).symm.trans ((congrFun eqL j).trans (lv' j hj))
  have R := tagged fun j hj => (rv j hj).symm.trans ((congrFun eqR j).trans (rv' j hj))
  rw [←L,←R,b.logical.sources,←a.logical.sources]
  exact fixed z mz

def PointsAt (h : Heap) (i addr : ℕ) :=
  ∃ row q, h.lookup i = some row ∧ h.lookup addr = some q ∧ (row 8 = q 2 ∨ row 9 = q 2)

theorem Layout.detect (a : Layout x root I u h) (vis : p ∈ I.visible)
    (win : Tie.leader I ∅ p = true) (chords : Chords x true) :
    Tip x p ↔ ∃ i ∈ (x.cuts true).map Cut.addr, PointsAt h i (u p) := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  have nm := a.logical.names _ vis
  rw [win] at nm
  obtain ⟨v,mv,pt,addr⟩ := nm
  obtain ⟨q,rd,cache,_⟩ := (Extract.vertex live ov (inAll mv)).loc
  rw [←addr]
  have same (z : Loc) (mz : z ∈ x.lane true) : z.point = real ∅ true p ↔ z.cache = v.cache := by
    rw [←pt]
    have nd := (List.nodup_cons.mp live.graph.unique).2
    have ids := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp nd).1).1).1).2.1
    exact ⟨fun e => congrArg Loc.cache (List.inj_on_of_nodup_map (simple_source a.logical true) mz mv e),
      fun e => congrArg Loc.point (List.inj_on_of_nodup_map ids (inAll mz) (inAll mv) e)⟩
  constructor
  · rintro ⟨c,mc,tip⟩
    obtain ⟨l,r,br,row,lk,lo,hi⟩ := ov.endpoints _ _ mc
    refine ⟨_,List.mem_map_of_mem mc,row,q,lk,rd,?_⟩
    rw [lo,hi,cache,Word.ptr.injEq,Word.ptr.injEq,←same _ br.left,←same _ br.right,br.leftTip (chords c mc).1,br.rightTip (chords c mc).2]
    exact tip
  rintro ⟨i,mem,row,q',lk,rd',hit⟩
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,r,br,w,lk',lo,hi⟩ := ov.endpoints _ _ mc
  obtain rfl := Option.some.inj (lk.symm.trans lk')
  obtain rfl := Option.some.inj (rd.symm.trans rd')
  rw [lo,hi,cache,Word.ptr.injEq,Word.ptr.injEq,←same _ br.left,←same _ br.right,br.leftTip (chords c mc).1,br.rightTip (chords c mc).2] at hit
  exact ⟨c,mc,hit⟩

theorem Layout.transfer (a : Layout x root I u h) (b : Layout y root I u h)
    (vis : p ∈ I.visible) (win : Tie.leader I ∅ p = true) (cx : Chords x true) (cy : Chords y true) : Tip x p ↔ Tip y p := by
  rw [a.detect vis win cx,b.detect vis win cy,a.cuts b]

end DCH.Unified.Merger.SpineFront
