module

public import DCH.Merger.Machine.BridgeRequestEvent

/-! The two directional event lists store a signed column in field zero.
Filter a candidate event by reading that column and the two surviving guard
handles. The test needs no partner lookup, even for coincident ray events. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

/-- A forward list includes its left boundary. An event on the reverse
list includes its right boundary. A finite crossing cannot lie at a
visible guard strictly within its assigned bridge. -/
private def past (rev : Bool) (x g : ℝ) : Prop := if rev then g < x else g ≤ x

private theorem past_iff {S : Finset Point} {z : Tagged} {l r g : Point}
    (edge : Adjacent (upperVertices S) l r) (hg : g ∈ upperVertices S)
    (span : z.tag.InSpan l r z.point.1) :
    past (mirrored z.tag) z.point.1 g.1 ↔ afterGuard z g := by
  cases tag : z.tag with
  | leftRay => simp [tag,mirrored,past,afterGuard]
  | rightRay => simp [tag,mirrored,past,afterGuard,le_iff_lt_or_eq]
  | finite =>
    rw [tag] at span
    have no : g.1 ≠ z.point.1 := by
      intro eq
      exact span.2.not_ge (eq ▸ edge.2.2.2 g hg (eq ▸ span.1))
    simp [tag,mirrored,past,afterGuard,le_iff_lt_or_eq,no]

private def keep (rev upper : Bool) (x : ℝ) (guard : Option Cell) :=
  ∀ c ∈ guard, if upper then ¬past rev x c.point.1 else past rev x c.point.1

def checkGuard (rev upper : Bool) (guard : Reg) : Code :=
  let reject := assign (.clear 18)
  let test := if rev then Comparison.less 31 30 else Comparison.less 30 31
  let rejectOnTrue := upper == rev
  .branch (.equal guard 5) .skip
    (.seq (getX guard 31) (.branch test (if rejectOnTrue then reject else .skip)
      (if rejectOnTrue then .skip else reject)))

private theorem checkGuard_exec {s : Mem} (rev upper : Bool) (g : Reg) (guard : Option Cell) (x : ℝ)
    (cursor : s.reg g = word guard) (loaded : s.reg 30 = .scalar x) (zero : s.reg 5 = .nil)
    (valid : ∀ c ∈ guard, HasPayload s.heap c) :
    ∃ t, (checkGuard rev upper g).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 18 = (if keep rev upper x guard then s.reg 18 else .nil) ∧
      ∀ i, i ≠ 18 → i ≠ 31 → t.reg i = s.reg i := by
  cases guard with
  | none =>
    exact ⟨s,by simp [checkGuard,Script.exec,Comparison.target,cursor,word,zero],
      rfl,by simp [keep],fun _ _ _ => rfl⟩
  | some c =>
    have ptr : s.reg g = .ptr c.addr := cursor
    let v := (s.put 31 (.ptr c.base)).put 31 (.scalar c.point.1)
    have get : (getX g 31).exec s = some v := getX_exec (valid c rfl) ptr
    have held (i : Reg) (ne : i ≠ 31) : v.reg i = s.reg i :=
      (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)
    have xv : v.reg 30 = .scalar x := (held _ (by decide)).trans loaded
    have gv : v.reg 31 = .scalar c.point.1 := by simp [v,Store.put]
    by_cases pass : keep rev upper x (some c)
    · refine ⟨v,?_,rfl,by simpa [pass] using held 18 (by decide),fun i _ ne => held i ne⟩
      cases rev <;> cases upper <;>
        simp_all [keep,past,checkGuard,Script.exec,Comparison.target,word]
    · refine ⟨v.put 18 .nil,?_,rfl,by simp [pass,Store.put],?_⟩
      · cases rev <;> cases upper <;>
          simp_all [keep,past,checkGuard,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,word]
      · intro i n18 n31
        exact (Function.update_of_ne n18 ..).trans (held i n31)

/-- Compare an already-loaded column to one public guard. The flag can
also be the result of a direct endpoint height test. -/
theorem checkGuard_column {s : Mem} (rev upper : Bool) (g : Reg) (guard : Option Cell) (x : ℝ)
    (cursor : s.reg g=word guard) (loaded : s.reg 30=.scalar x) (zero : s.reg 5=.nil)
    (valid : ∀ c∈guard,HasPayload s.heap c) :
    ∃ t,(checkGuard rev upper g).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if ∀ c∈guard,(if upper then ¬(if rev then c.point.1<x else c.point.1≤x)
        else (if rev then c.point.1<x else c.point.1≤x)) then s.reg 18 else .nil) ∧
      ∀ i,i≠18 → i≠31 → t.reg i=s.reg i :=
  by
    obtain ⟨t,act,mem,flag,regs⟩ := checkGuard_exec rev upper g guard x cursor loaded zero valid
    refine ⟨t,act,mem,?_,regs⟩
    rw [flag];exact if_congr Iff.rfl rfl rfl

/-- Register 36 points to the event. Registers 1 and 3 hold its two optional
public guard handles. The result in register 18 is the original event
pointer on acceptance and nil on rejection. -/
def requestGate (rev : Bool) : Code :=
  .seq (load 36 0 30) (.seq (if rev then assign (.arithmetic .sub 19 30 30) else .skip)
    (.seq (assign (.copy 36 18)) (.seq (checkGuard rev false 1) (checkGuard rev true 3))))

private theorem requestGate_exec {s : Mem} (rev : Bool) (i : ℕ) (x : ℝ) (lo hi : Option Cell)
    (event : s.reg 36 = .ptr i) (column : read s.heap i 0 = some (.scalar (coord rev x)))
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi)
    (nil_ : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c) :
    ∃ t, (requestGate rev).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 18 = (if keep rev false x lo ∧ keep rev true x hi then .ptr i else .nil) ∧
      ∀ k, k ≠ 18 → k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  let u := s.put 30 (.scalar (coord rev x))
  let v := s.put 30 (.scalar x)
  have load_ : (load 36 0 30).exec s = some u := read_exec event column
  have norm : (if rev then (assign (.arithmetic .sub 19 30 30) : Code) else .skip).exec u = some v := by
    cases rev <;> simp [u,v,coord,Script.exec,assign,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,zero,Function.update_idem]
  let w := v.put 18 (.ptr i)
  have cp : (assign (.copy 36 18) : Code).exec v = some w := by
    simp [w,v,Script.exec,assign,Atom.exec,Assignment.eval,Store.put,event]
  have initial (k : Reg) (a : k ≠ 18) (b : k ≠ 30) : w.reg k = s.reg k :=
    (Function.update_of_ne a ..).trans (Function.update_of_ne b ..)
  have atX : w.reg 30 = .scalar x := by simp [w,v,Store.put]
  obtain ⟨w',testL,heapL,flagL,restL⟩ := checkGuard_exec (s := w) rev false 1 lo x
    ((initial _ (by decide) (by decide)).trans left) atX
    ((initial _ (by decide) (by decide)).trans nil_) lv
  obtain ⟨t,testR,heapR,flagR,restR⟩ := checkGuard_exec (s := w') rev true 3 hi x
    ((restL _ (by decide) (by decide)).trans ((initial _ (by decide) (by decide)).trans right))
    ((restL _ (by decide) (by decide)).trans atX)
    ((restL _ (by decide) (by decide)).trans ((initial _ (by decide) (by decide)).trans nil_))
    (heapL ▸ rv)
  refine ⟨t,by simp only [requestGate,Script.exec,load_,norm,cp,testL,testR,Option.bind_some],
    heapR.trans heapL,?_,fun k a b c => (restR k a c).trans ((restL k a c).trans (initial k a b))⟩
  rw [flagR,flagL]
  by_cases a : keep rev false x lo <;> by_cases b : keep rev true x hi <;> simp [a,b,w,Store.put]

/-- On a legal removal, the physical guard test accepts exactly the
requests whose assigned mixed edge must be installed at the splice. -/
theorem requestGate_action {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible = pre ++ p :: post)
    {z : Tagged} {e : Point × Point} (addr : Assigned (I.replace d p L) z e)
    (s : Mem) (i : ℕ) (lo hi : Option Cell)
    (leftGuard : lo.map Cell.point = pre.getLast?) (rightGuard : hi.map Cell.point = post.head?)
    (event : s.reg 36 = .ptr i) (column : read s.heap i 0 = some (.scalar (coord (mirrored z.tag) z.point.1)))
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi)
    (nil_ : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c) :
    ∃ t, (requestGate (mirrored z.tag)).exec s=some t ∧ t.heap = s.heap ∧
      t.reg 18 = (if Needed I (I.replace d p L) post e then .ptr i else .nil) ∧
      ∀ k, k ≠ 18 → k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  let J := I.replace d p L
  obtain ⟨t,exec,heap,flag,frame⟩ := requestGate_exec (mirrored z.tag) i z.point.1 lo hi
    event column left right nil_ zero lv rv
  refine ⟨t,exec,heap,?_,frame⟩
  have shape : J.visible = pre ++ I.report J ++ post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have loVis {c} (h : c ∈ lo) : c.point ∈ upperVertices J.points := by
    have last : c.point ∈ pre.getLast? := leftGuard ▸ Option.mem_map.mpr ⟨c,h,rfl⟩
    apply mem_upperChain.mp
    change c.point ∈ J.visible
    rw [shape]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? last))
  have hiVis {c} (h : c ∈ hi) : c.point ∈ upperVertices J.points := by
    have head_ : c.point ∈ post.head? := rightGuard ▸ Option.mem_map.mpr ⟨c,h,rfl⟩
    apply mem_upperChain.mp
    change c.point ∈ J.visible
    rw [shape]
    exact List.mem_append_right _ (List.mem_of_mem_head? head_)
  have accept : keep (mirrored z.tag) false z.point.1 lo ∧ keep (mirrored z.tag) true z.point.1 hi ↔
      activeTag pre.getLast? post.head? z := by
    rw [← leftGuard, ← rightGuard]
    simp only [keep, Bool.false_eq_true, ↓reduceIte, activeTag, Option.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun c h => (past_iff addr.1 (loVis h) addr.2.1).mp (a c h),
        fun c h => (past_iff addr.1 (hiVis h) addr.2.1).not.mp (b c h)⟩
    · rintro ⟨a,b⟩
      exact ⟨fun c h => (past_iff addr.1 (loVis h) addr.2.1).mpr (a c h),
        fun c h => (past_iff addr.1 (hiVis h) addr.2.1).not.mpr (b c h)⟩
  have cross : e.1 ∉ J.side (chooseSide J e.2) := by
    rcases addr.2.2 with forward | back
    · have h : e.2 ∉ J.left := fun hx => forward.2.2.2 (List.mem_toFinset.mpr hx)
      simpa [chooseSide,h,Inputs.side] using forward.2.1
    · have h : e.2 ∈ J.left := List.mem_toFinset.mp back.2.2.1
      simpa [chooseSide,h,Inputs.side] using back.2.1
  have needed : e.2 ∈ editedEnds I J post ↔ Needed I J post e :=
    ⟨fun h => ⟨h,addr.1,cross⟩, fun h => h.1⟩
  rw [flag, if_congr (accept.trans ((activeTag_iff legal gone cut addr).trans needed)) rfl rfl]

theorem requestGate_runs {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible = pre ++ p :: post)
    {z : Tagged} {e : Point × Point} (addr : Assigned (I.replace d p L) z e)
    (s : Mem) (i : ℕ) (lo hi : Option Cell)
    (leftGuard : lo.map Cell.point = pre.getLast?) (rightGuard : hi.map Cell.point = post.head?)
    (event : s.reg 36 = .ptr i) (column : read s.heap i 0 = some (.scalar (coord (mirrored z.tag) z.point.1)))
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi)
    (nil_ : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c) :
    ∃ t, ((requestGate (mirrored z.tag)).code 5).Runs s t 23 s.size ∧ t.heap = s.heap ∧
      t.reg 18 = (if Needed I (I.replace d p L) post e then .ptr i else .nil) ∧
      ∀ k, k ≠ 18 → k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by

  obtain ⟨t,act,heap,flag,frame⟩ := requestGate_action legal gone cut addr s i lo hi leftGuard rightGuard
    event column left right nil_ zero lv rv
  have budget : (requestGate (mirrored z.tag)).cost ≤ 23 := by cases z.tag <;> decide
  exact ⟨t,((Script.sound _ 5 act).1).mono budget le_rfl,heap,flag,frame⟩

end DCH.Merger.Physical.BridgeCode
