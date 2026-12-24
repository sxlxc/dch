module

public import DCH.Merger.Machine.BridgeRayMove

/-! A fixed endpoint's old finger survives a splice unless it is the
deleted cell. In that case restart at its old predecessor, or the
patched head when the deleted cell was first. Only inserted cells
can be crossed by the repair. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

theorem frontier_skip_prefix (left : Bool) (x : ℝ) (pre : List Cell) (b : Cell) (bs : List Cell)
    (ord : (pre++b::bs).Pairwise (fun a c => axis left a.point < axis left c.point))
    (le : axis left b.point≤x) : frontier left x (pre++b::bs)=frontier left x (b::bs) := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    have tail := (List.pairwise_cons.mp ord).2
    rw [←ih tail]
    cases as with
    | nil => simp [frontier,not_lt.mpr le]
    | cons q qs =>
      have low := (List.pairwise_cons.mp tail).1 b (by simp)
      change frontier left x (a::q::(qs++b::bs))=frontier left x (q::(qs++b::bs))
      rw [frontier,ite_eq_right (not_lt.mpr (low.le.trans le))]

private theorem cursor_some (left : Bool) (x : ℝ) (c : Cell) (cs : List Cell) :
    ∃ b∈c::cs,(frontier left x (c::cs)).head?=some b := by
  induction cs generalizing c with
  | nil => exact ⟨c,by simp,rfl⟩
  | cons a as ih =>
    rw [frontier];split
    · exact ⟨c,by simp,rfl⟩
    · obtain ⟨b,m,h⟩ := ih a;exact ⟨b,.tail _ m,h⟩

private theorem stopped (left : Bool) (x : ℝ) (xs : List Cell) :
    crossed left x (frontier left x xs)=[] := by
  match xs with
  | [] | [_] => rfl
  | a::b::bs =>
    rw [frontier];split
    next h => simp [crossed,h]
    next => exact stopped left x (b::bs)
termination_by xs.length

private theorem bounded {left : Bool} {x : ℝ} {xs fresh post : List Cell}
    (part : xs.tail.Sublist (fresh++post))
    (ord : xs.Pairwise (fun a b => axis left a.point<axis left b.point))
    (after_ : ∀ b∈post,x<axis left b.point) : (crossed left x xs).length≤fresh.length := by
  have items := crossed_tail left x xs
  have sub := items.trans (List.tail_sublist xs)
  have distinct : (crossed left x xs).Nodup := (ord.sublist sub).imp fun lt eq => lt.ne (congrArg (fun q : Cell => axis left q.point) eq)
  have included : (crossed left x xs).toFinset⊆fresh.toFinset := by
    intro q m
    have mem := List.mem_toFinset.mp m
    apply List.mem_toFinset.mpr
    exact (List.mem_append.mp ((items.trans part).subset mem)).resolve_right fun h => (after_ q h).not_ge (crossed_before left x xs q mem)
  exact (List.toFinset_card_of_nodup distinct ▸ Finset.card_le_card included).trans (List.toFinset_card_le _)

def restart (old : Option Cell) (pivot : Cell) (pred first : Option Cell) : Option Cell :=
  if old.map Cell.addr=some pivot.addr then pred.or first else old

private theorem in_post {left : Bool} {x : ℝ} {post : List Cell} {b pivot : Cell} {pre fresh : List Cell}
    (old : (pre++pivot::b::post).Pairwise (fun a c => axis left a.point<axis left c.point))
    (new_ : (pre++fresh++b::post).Pairwise (fun a c => axis left a.point<axis left c.point))
    (away : ∀ q∈b::post,q.addr≠pivot.addr) (low : axis left b.point≤x) :
    let X := pre++fresh++b::post
    let prior := (frontier left x (pre++pivot::b::post)).head?
    ∃ start,start<:+X ∧ start.head?=restart prior pivot pre.getLast? X.head? ∧
      frontier left x start=frontier left x X ∧ (crossed left x start).length≤fresh.length := by
  let start := frontier left x (b::post)
  have was : frontier left x (pre++pivot::b::post)=start := by
    simpa [List.append_assoc,start] using frontier_skip_prefix left x (pre++[pivot]) b post (by simpa [List.append_assoc] using old) low
  have now := frontier_skip_prefix left x (pre++fresh) b post new_ low
  obtain ⟨q,m,found⟩ := cursor_some left x b post
  refine ⟨start,(frontier_suffix ..).trans ⟨pre++fresh,rfl⟩,?_,?_,by simp [start,stopped]⟩
  · simp [restart,was,start,found,away q m]
  · rw [now];exact frontier_advance le_rfl _

private theorem beyond {left : Bool} {x : ℝ} {post : List Cell}
    (order : post.Pairwise (fun a b => axis left a.point<axis left b.point))
    (none_ : ¬∃ b bs,post=b::bs ∧ axis left b.point≤x) : ∀ q∈post,x<axis left q.point := by
  cases post with
  | nil => simp
  | cons b bs =>
    have hi : x<axis left b.point := lt_of_not_ge fun le => none_ ⟨b,bs,rfl,le⟩
    intro q mem;rcases List.mem_cons.mp mem with rfl|m;exact hi;exact hi.trans ((List.pairwise_cons.mp order).1 _ m)

/-- The native restart pointer names a live suffix of the patched
thread. The repair from that suffix visits at most the inserted cells. -/
theorem stationary_suffix (left : Bool) (x : ℝ) (pre : List Cell) (pivot : Cell) (post fresh : List Cell)
    (old : (pre++pivot::post).Pairwise (fun a b => axis left a.point<axis left b.point))
    (new_ : (pre++fresh++post).Pairwise (fun a b => axis left a.point<axis left b.point))
    (away : ∀ q∈pre++post,q.addr≠pivot.addr) :
    let X := pre++fresh++post
    let prior := (frontier left x (pre++pivot::post)).head?
    ∃ start,start<:+X ∧ start.head?=restart prior pivot pre.getLast? X.head? ∧
      frontier left x start=frontier left x X ∧ (crossed left x start).length≤fresh.length := by
  by_cases late : ∃ b bs,post=b::bs ∧ axis left b.point≤x
  · obtain ⟨b,bs,rfl,le⟩ := late
    exact in_post old new_ (fun q m => away q (List.mem_append_right _ m)) le
  have high := beyond (List.pairwise_cons.mp (List.pairwise_append.mp old).2.1).2 late
  have pivotPos : (frontier left x (pivot::post)).head?=some pivot := by
    cases post with
    | nil => rfl
    | cons b bs => simp [frontier,high b (by simp)]
  match pre with
  | [] =>
    refine ⟨fresh++post,⟨[],rfl⟩,?_,rfl,bounded (List.tail_sublist _) new_ high⟩
    simp [restart,pivotPos]
  | [a] =>
    have starts : (frontier left x (a::pivot::post)).head?=some a ∨
        (frontier left x (a::pivot::post)).head?=some pivot := by rw [frontier];split;exact Or.inl rfl;exact Or.inr pivotPos
    refine ⟨a::(fresh++post),⟨[],rfl⟩,?_,rfl,bounded (List.Sublist.refl _) new_ high⟩
    obtain h|h := starts <;> simp [restart,h]
  | a::b::bs =>
    by_cases before : x<axis left b.point
    · refine ⟨a::b::(bs++fresh++post),⟨[],rfl⟩,?_,rfl,?_⟩
      · simp [restart,frontier,before,away a (by simp)]
      · simp [crossed,before]
    · obtain ⟨start,sub,head_,same,pay⟩ := stationary_suffix left x (b::bs) pivot post fresh
        (List.pairwise_cons.mp old).2 (List.pairwise_cons.mp new_).2 (fun q m => away q (.tail _ m))
      refine ⟨start,sub.trans ⟨[a],rfl⟩,?_,?_,pay⟩
      · simpa [frontier,before,restart,List.getLast?_cons,Option.or] using head_
      · simpa [frontier,before] using same
termination_by pre.length

end DCH.Merger.Physical.BridgeCode.RayScan
