module

public import DCH.Parametric.ChunkBorder

/-! Costed local repair of the physical chunk catalog. The patch returns
retired and born records, both bounding points, and the root of the
updated catalog. Every external record remains at its original name. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic ChainTree IntervalTree JoinDelete Cslib.Algorithms.Lean
open scoped Classical

def content (s : Tree) := (sequence s).map Piece.points

def Represents (s : Tree) (S : Finset Point) (h : ℕ) :=
  (content s).flatten = UpperChain S ∧ WellPacked h (content s)

def optPoints (a : Option Piece) := a.toList.flatMap Piece.points

def fragment (z : Neighbors3 Piece) (p : Point) (fresh : List Point) :=
  optPoints z.before ++ Merger.splice p fresh z.center.points ++ optPoints z.after_

structure Patch where
  tree : Tree
  retired : List Piece
  born : List Piece
  left : Option Point
  right : Option Point
  next : ℕ

def update (s : Tree) (base h : ℕ) (p : Point) (fresh : List Point) : TimeM ℕ Patch :=
  let atP := focusCall (key p) s
  match atP.ret with
  | none => ⟨⟨s,[],[],none,none,base⟩,atP.time+1⟩
  | some z =>
    let old := z.before.toList ++ [z.center] ++ z.after_.toList
    let lines := fragment z p fresh
    let part := packList h lines
    let made := pieces base part
    let write := Catalog.writeWindow s z.center.last (z.before.map Piece.last) (z.after_.map Piece.last) made
    let l := outsideLeft s z.before
    let r := outsideRight s z.after_
    ⟨⟨write.ret,old,made,l.ret,r.ret,base+made.length⟩,
      atP.time+l.time+r.time+write.time+Chunks.streamCost h Chunks.empty lines+
        4*lines.length+3*z.center.points.length+4*made.length+12⟩

def Border.cursor (b : Border) (left : List Point) (p : Point) (right : List Point) : ChunkCursor Point :=
  ⟨(b.pre.map Piece.points).reverse,left,p,right,b.post.map Piece.points⟩

theorem Border.old (b : Border) (c : Piece) {p l r} (split : c.points = l++p::r) :
    (b.cursor l p r).old = ((b.pre++c::b.post).map Piece.points) := by
  simp [cursor,ChunkCursor.old,split]

theorem Border.changed (b : Border) (c : Piece) {p l r} (split : c.points = l++p::r) (fresh : List Point)
    (nd : p ∉ l) : (b.cursor l p r).changed fresh = fragment ⟨b.prev,c,b.next⟩ p fresh := by
  have last : (b.pre.map Piece.points).reverse.headD [] = optPoints b.prev := by
    cases e : b.prev <;> simp [Border.pre,optPoints,e,b.leftEdge]
  have first : (b.post.map Piece.points).headD [] = optPoints b.next := by
    cases e : b.next <;> simp [Border.post,optPoints,e,b.rightEdge]
  simp only [cursor,ChunkCursor.changed,fragment,split,Merger.splice_at _ _ _ _ nd,last,first,List.append_assoc]

theorem Border.repaired (b : Border) (l : List Point) (p : Point) (r fresh : List Point) (h : ℕ) :
    (b.cursor l p r).repaired h fresh =
      b.left.map Piece.points++packList h ((b.cursor l p r).changed fresh)++b.right.map Piece.points := by
  have left : (b.pre.map Piece.points).reverse.tail.reverse = b.left.map Piece.points := by
    cases e : b.prev <;> simp [Border.pre,e,b.leftEdge]
  have right : (b.post.map Piece.points).tail = b.right.map Piece.points := by
    cases e : b.next <;> simp [Border.post,e,b.rightEdge]
  simp only [ChunkCursor.repaired,cursor,left,right]

theorem packs_count (h : ℕ) (pos : 0 < h) (xs : List Point) :
    (packList h xs).length ≤ xs.length := by
  let cs := packList h xs
  have part := packList_spec h pos xs
  have many : cs.length ≤ cs.flatten.length := by
    rw [List.length_flatten]; simpa using List.sum_le_sum (l := cs) (f := fun _ => 1) (g := List.length)
      (fun a ha => (part.2 a ha).1)
  exact many.trans_eq (congrArg List.length part.1)

/-- The coordinates returned as bounds are the actual neighboring
vertices of the complete post-deletion chain. The very same L and R
piece records survive both before and after the edit. -/
theorem update_complete (s : Tree) (S : Finset Point) (h base : ℕ) (pos : 0 < h) (rep : Represents s S h)
    (p : Point) (seen : p ∈ UpperChain S) (fresh : List Point) (exposed : fresh = newlyVisible S (S.erase p)) :
    let call := update s base h p fresh
    let z := call.ret
    Represents z.tree (S.erase p) h ∧
      (∃ L R : List Piece, sequence s = L++z.retired++R ∧ sequence z.tree = L++z.born++R ∧
        z.left = (L.flatMap Piece.points).getLast? ∧ z.right = (R.flatMap Piece.points).head? ∧
        (L ≠ [] → (z.born.flatMap Piece.points).head? = (z.retired.flatMap Piece.points).head?) ∧
        (R ≠ [] → (z.born.flatMap Piece.points).getLast? = (z.retired.flatMap Piece.points).getLast?)) ∧
      z.retired.length ≤ 3 ∧ z.born.map Piece.name = List.range' base z.born.length ∧
      z.next = base+z.born.length ∧ z.born.length*h ≤ fresh.length+7*h ∧
      call.time ≤ 129*(sequence s).length.log2+32*fresh.length+200*h+40 := by
  have flat : (sequence s).flatMap Piece.points = UpperChain S := rep.1
  have ordered' : ((sequence s).flatMap Piece.points).Pairwise (fun a b => a.1 < b.1) := flat ▸ upperChain_increasing S
  obtain ⟨c,hc,hp⟩ := List.mem_flatMap.mp (flat ▸ seen)
  obtain ⟨L,R,parts⟩ := List.append_of_mem hc
  obtain ⟨b,left,right⟩ := Border.around L R
  rw [←left,←right] at parts
  obtain ⟨l,r,split⟩ := List.append_of_mem hp
  let w := b.cursor l p r
  let focus : Neighbors3 Piece := ⟨b.prev,c,b.next⟩
  have found : (focusCall (key p) s).ret = some focus := by simpa [focus,b.close.1,b.close.2] using focus_hit parts hp ordered'
  have cSort := (List.pairwise_flatMap.mp ordered').1 c hc
  have absent : p ∉ l := by
    rw [split] at cSort
    intro inL; exact ((List.pairwise_append.mp cSort).2.2 p inL p List.mem_cons_self).false
  have old : w.old = content s := (b.old c split).trans (congrArg (List.map Piece.points) parts).symm
  have part := packList_spec h pos (w.changed fresh)
  let cs := packList h (w.changed fresh)
  let made := pieces base cs
  obtain ⟨data,names⟩ := pieces_spec base cs (fun k hk => List.ne_nil_of_length_pos (part.2 k hk).1)
  have len : made.length = cs.length := by simpa using congrArg List.length data
  have window : sequence s = b.left ++ b.prev.toList ++ [c] ++ b.next.toList ++ b.right := by
    simpa [Border.pre,Border.post,List.append_assoc] using parts
  let write := Catalog.writeWindow s c.last (b.prev.map Piece.last) (b.next.map Piece.last) made
  have ⟨written,pay⟩ := Catalog.writeWindow_spec b.left b.right b.prev b.next c window (ends_order ordered') made
  have ⟨lo,hi,edgeCost⟩ := exterior b c parts ordered'
  have span : fragment focus p fresh = w.changed fresh := (b.changed c split fresh absent).symm
  have after : content write.ret = w.repaired h fresh := by
    change (sequence write.ret).map Piece.points = _
    rw [written,b.repaired,List.map_append,List.map_append,show made.map Piece.points=cs from data]
  have contentEq : made.flatMap Piece.points = fragment focus p fresh := by
    change (made.map Piece.points).flatten = _
    rw [show made.map Piece.points = cs from data,span]; exact part.1
  let retired := b.prev.toList++[c]++b.next.toList
  have leftKeep (nz : b.left ≠ []) : (made.flatMap Piece.points).head? = (retired.flatMap Piece.points).head? := by
    cases e : b.prev with
    | none => exact (nz (b.leftEdge e)).elim
    | some a => rw [contentEq]; simp [fragment,focus,retired,optPoints,e,Piece.points,List.append_assoc]
  have rightKeep (nz : b.right ≠ []) : (made.flatMap Piece.points).getLast? = (retired.flatMap Piece.points).getLast? := by
    cases e : b.next with
    | none => exact (nz (b.rightEdge e)).elim
    | some a =>
      rw [contentEq]
      simp only [fragment,focus,retired,optPoints,e,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Option.toList_some,List.getLast?_append,show a.points.getLast? = some a.last from a.endpoint]
      rfl
  have partition : Represents write.ret (S.erase p) h := by
    have physical := erased_chunks w S (old ▸ rep.1) h pos
    refine ⟨?_,?_⟩
    · rw [after,exposed]; exact physical
    · rw [after]; exact w.well_repaired h pos (old ▸ rep.2) _
  have changedSize := w.changed_size h (old ▸ rep.2) fresh
  have packTime := (Chunks.pack h pos (w.changed fresh)).2.2.2
  have num := pack_count h pos (w.changed fresh)
  have created := packs_count h pos (w.changed fresh)
  have small : c.points.length < 2*h := (rep.2 _ (List.mem_map_of_mem hc)).2.1
  have mainTime := focus_cost (key p) s
  dsimp only
  simp only [update,found,focus,show fragment ⟨b.prev,c,b.next⟩ p fresh = w.changed fresh from span]
  change Represents write.ret (S.erase p) h ∧ _ ∧ _ ∧ made.map Piece.name = List.range' base made.length ∧
    _ ∧ made.length*h ≤ fresh.length+7*h ∧ _
  refine ⟨partition,⟨b.left,b.right,by simpa [List.append_assoc] using window,written,lo.trans (points_last _).symm,
    hi.trans (points_first _).symm,leftKeep,rightKeep⟩,?_,by rwa [len],trivial,?_,?_⟩
  · cases b.prev <;> cases b.next <;> simp
  · change cs.length*h ≤ _ at num; rw [len]; omega
  · change (focusCall (key p) s).time+(outsideLeft s b.prev).time+(outsideRight s b.next).time+write.time+
      Chunks.streamCost h Chunks.empty (w.changed fresh)+4*(w.changed fresh).length+3*c.points.length+4*made.length+12 ≤ _
    change write.time ≤ _+8*made.length+6 at pay
    change cs.length ≤ _ at created
    omega

theorem update_ok (s : Tree) (S : Finset Point) (h base : ℕ) (pos : 0 < h) (rep : Represents s S h)
    (p : Point) (seen : p ∈ UpperChain S) (fresh : List Point) (exposed : fresh = newlyVisible S (S.erase p)) :
    let call := update s base h p fresh
    let z := call.ret
    Represents z.tree (S.erase p) h ∧
      (∃ L R : List Piece, sequence s = L++z.retired++R ∧ sequence z.tree = L++z.born++R ∧
        z.left = (L.flatMap Piece.points).getLast? ∧ z.right = (R.flatMap Piece.points).head?) ∧
      z.retired.length ≤ 3 ∧ z.born.map Piece.name = List.range' base z.born.length ∧
      z.next = base+z.born.length ∧ z.born.length*h ≤ fresh.length+7*h ∧
      call.time ≤ 129*(sequence s).length.log2+32*fresh.length+200*h+40 := by
  obtain ⟨rep',⟨l,r,old,new_,left,right,_,_⟩,more⟩ := update_complete s S h base pos rep p seen fresh exposed
  exact ⟨rep',⟨l,r,old,new_,left,right⟩,more⟩

end DCH.Parametric.Outer.Catalog
