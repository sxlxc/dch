module

public import DCH.Merger.Machine.BridgeRequestGate
public import DCH.Merger.Machine.BridgeRequestCost
public import DCH.Merger.Machine.EventPacket

/-! Thread the selected candidate rows into a work list in field four.
Fields zero through three still hold the signed column, original stream
link, and both partner handles after this pass. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RequestQueue
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def testCursor : Code := .branch (.equal 36 5) (set 37 0) (set 37 1)
def pushRow : Code := .seq (putField 36 4 20) (assign (.copy 36 20))
def nextRow : Code := .seq (.branch (.equal 18 5) .skip pushRow) (.seq (load 36 1 36) testCursor)
def pass (rev : Bool) : Routine R F :=
  .repeatWhile (.less 19 37) 5 (.seq 5 ((requestGate rev).code 5) (nextRow.code 5))
def program (rev : Bool) : Routine R F := .seq 5 (testCursor.code 5) (pass rev)

theorem tested (s : Mem) :
    testCursor.exec s = some (s.put 37 (.scalar (if s.reg 36 = s.reg 5 then 0 else 1))) := by
  by_cases eq : s.reg 36 = s.reg 5 <;> simp [testCursor,Script.exec,Comparison.target,eq,set,assign,Atom.exec,Assignment.eval]

def enqueue (keep : Prop) [Decidable keep] (a : ℕ) (acc : List ℕ) :=
  if keep then a :: acc else acc

theorem nextRow_exec (s : Mem) (a : ℕ) (next : Word) (acc : List ℕ) (take : Prop)
    (land : s.reg 36 = .ptr a) (link : read s.heap a 1 = some next) (nil_ : s.reg 5 = .nil)
    (head_ : s.reg 20 = nextAt acc .nil) (flag : s.reg 18 = if take then .ptr a else .nil)
    (chain : Links s.heap 4 acc .nil) (new_ : a ∉ acc) :
    ∃ t, nextRow.exec s = some t ∧ t.heap.keys = s.heap.keys ∧
      t.reg 36 = next ∧ t.reg 37 = .scalar (if next = .nil then 0 else 1) ∧
      t.reg 20 = nextAt (enqueue take a acc) .nil ∧ Links t.heap 4 (enqueue take a acc) .nil ∧
      (∀ b f, b ≠ a ∨ f ≠ 4 → read t.heap b f = read s.heap b f) ∧
      ∀ k, k ≠ 37 → k ≠ 36 → k ≠ 20 → t.reg k = s.reg k := by
  obtain ⟨_,row,_⟩ := fetch link
  have live : a ∈ s.heap.keys := Finmap.mem_of_lookup_eq_some row
  let n := enqueue take a acc
  have step : ∃ u, (.branch (.equal 18 5) .skip pushRow : Code).exec s = some u ∧
      u.heap.keys = s.heap.keys ∧ u.reg 20 = nextAt n .nil ∧ Links u.heap 4 n .nil ∧
      (∀ b f, b ≠ a ∨ f ≠ 4 → read u.heap b f = read s.heap b f) ∧ ∀ k, k ≠ 20 → u.reg k = s.reg k := by
    by_cases chosen : take
    · let m : Mem := {s with heap := setField s.heap a 4 (s.reg 20)}
      let u := m.put 20 (.ptr a)
      have wr : (putField 36 4 20).exec s = some m := putField_exec land live
      have cp : (assign (.copy 36 20) : Code).exec m = some u := by
        simp [u,m,Script.exec,assign,Atom.exec,Assignment.eval,land]
      have frame (b f) (safe : b ≠ a ∨ f ≠ 4) : read u.heap b f = read s.heap b f := by
        simp [u,m,set_read live,not_and_or.mpr safe,Store.put]
      refine ⟨u,by simp [Script.exec,Comparison.target,flag,chosen,nil_,pushRow,wr,cp],
        set_keys ..,by simp [u,n,enqueue,chosen,nextAt,Store.put],?_,frame,fun k h => Function.update_of_ne h ..⟩
      simp only [n,enqueue,ite_eq_left chosen,Links]
      exact ⟨by simp [u,m,Store.put,set_read live,head_],chain.copy (fun b hb => frame b 4 (.inl (fun eq => new_ (eq ▸ hb))))⟩
    · refine ⟨s,by simp [Script.exec,Comparison.target,flag,chosen,nil_],rfl,
        by simpa [n,enqueue,chosen] using head_,by simpa [n,enqueue,chosen] using chain,
        fun _ _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨u,add,keys,first,links,frame,regs⟩ := step
  let v := u.put 36 next
  have rd : (load 36 1 36).exec u = some v := read_exec ((regs _ (by decide)).trans land)
    ((frame a 1 (.inr (by decide))).trans link)
  refine ⟨v.put 37 (.scalar (if next = .nil then 0 else 1)),?_,keys,rfl,rfl,first,links,frame,?_⟩
  · have nilV : v.reg 5 = .nil := (regs _ (by decide)).trans nil_
    unfold nextRow
    rw [Script.exec,add,Option.bind_some,Script.exec,rd,Option.bind_some,tested v,nilV]
    rfl
  · intro k a b c
    exact (Function.update_of_ne a ..).trans ((Function.update_of_ne b ..).trans (regs k c))

private abbrev Candidates := List (ℕ × Tagged)

theorem stream_copy {h k : Storage} (same : ∀ a f, f ≠ 4 → read k a f = read h a f)
    {cs : List Incidence.Cell} (s : Incidence.Stream h cs) : Incidence.Stream k cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨(same _ _ (by decide)).trans s.1,(same _ _ (by decide)).trans s.2.1,ih s.2.2⟩

private theorem guard_copy {h k : Storage} (same : ∀ a f, f ≠ 4 → read k a f = read h a f)
    {c : Cell} (g : HasPayload h c) : HasPayload k c := by
  obtain ⟨ptr,row,lk,x,y⟩ := g
  have rx : read k c.base 0 = some (.scalar c.point.1) := (same _ _ (by decide)).trans (by simp [FingerTree.Code.read,lk,x])
  have ry : read k c.base 1 = some (.scalar c.point.2) := (same _ _ (by decide)).trans (by simp [FingerTree.Code.read,lk,y])
  obtain ⟨r,lookup,x'⟩ := fetch rx
  exact ⟨(same _ _ (by decide)).trans ptr,r,lookup,x',by simpa [FingerTree.Code.read,lookup] using ry⟩

/-- The two guard ports, the constant registers, and the saved head of the
second stream survive traversal. -/
def Ports (s t : Mem) : Prop := ∀ k : Reg, k ∈ [1,3,5,19,38] → t.reg k = s.reg k

variable {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point}
private abbrev target (I : Inputs) (d : Bool) (p : Point) (L post : List Point)
    (edge : Tagged → Point × Point) (z : Tagged) := Needed I (I.replace d p L) post (edge z)

private theorem loop (legal : LegalReplace I d p L) (gone : p ∉ (I.replace d p L).points)
    (cut : I.visible = pre ++ p :: post) (edge : Tagged → Point × Point) (rev : Bool)
    (lo hi : Option Cell) (lg : lo.map Cell.point = pre.getLast?) (rg : hi.map Cell.point = post.head?)
    (cs : Candidates) (s : Mem) (acc : List ℕ)
    (order : ∀ q ∈ cs, mirrored q.2.tag = rev ∧ Assigned (I.replace d p L) q.2 (edge q.2))
    (stream : Incidence.Stream s.heap (EventPacket.slots rev cs))
    (unique : (cs.map Prod.fst ++ acc).Nodup)
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    (head_ : s.reg 20 = nextAt acc .nil) (links : Links s.heap 4 acc .nil)
    (cursor : s.reg 36 = Incidence.head (EventPacket.slots rev cs))
    (flag : s.reg 37 = .scalar (if s.reg 36 = .nil then 0 else 1)) :
    let output := ((cs.filter (fun q => target I d p L post edge q.2)).map Prod.fst).reverse ++ acc
    ∃ t, (pass rev).Runs s t (40 * cs.length + 1) s.size ∧ t.heap.keys = s.heap.keys ∧
      t.reg 20 = nextAt output .nil ∧ Links t.heap 4 output .nil ∧
      (∀ a f, a ∉ cs.map Prod.fst ∨ f ≠ 4 → read t.heap a f = read s.heap a f) ∧ Ports s t := by
  induction cs generalizing s acc with
  | nil =>
    have no : (Comparison.less 19 37).target s = some false := by
      simp [Comparison.target,zero,flag,cursor,EventPacket.slots,Incidence.head]
    exact ⟨s,by simpa [pass] using Routine.while_done (body := .seq 5 ((requestGate rev).code 5) (nextRow.code 5)) (reg := 5) no,
      rfl,by simpa using head_,by simpa using links,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | cons q cs ih =>
    let a := q.1
    let take := target I d p L post edge q.2
    let next := Incidence.head (EventPacket.slots rev cs)
    have ptr : s.reg 36 = .ptr a := cursor
    have go : (Comparison.less 19 37).target s = some true := by
      norm_num [Comparison.target,zero,flag,ptr]
    obtain ⟨mir,assigned⟩ := order q List.mem_cons_self
    obtain ⟨v,gate,hv,accepted,held⟩ := requestGate_runs legal gone cut assigned s a lo hi lg rg ptr
      (mir ▸ stream.1) left right nil_ zero lv rv
    rw [mir] at gate
    have both : (a :: cs.map Prod.fst ++ acc).Nodup := unique
    have separate := (List.nodup_cons.mp both).1
    have tail_ := (List.nodup_cons.mp both).2
    obtain ⟨u,step,keys,cur',flag',newHead,newLinks,frame,regs⟩ := nextRow_exec v a next acc take
      ((held _ (by decide) (by decide) (by decide)).trans ptr) (hv ▸ stream.2.1)
      ((held _ (by decide) (by decide) (by decide)).trans nil_)
      ((held _ (by decide) (by decide) (by decide)).trans head_) accepted (hv ▸ links)
      (fun h => separate (List.mem_append_right _ h))
    let acc' := enqueue take a acc
    have distinct : (cs.map Prod.fst ++ acc').Nodup := by
      by_cases b : take
      · simpa [acc',enqueue,b] using (List.perm_middle (a := a) (l₁ := cs.map Prod.fst) (l₂ := acc)).nodup_iff.mpr both
      · simpa [acc',enqueue,b] using tail_
    have saved (k : Reg) (c37 : k ≠ 37) (c36 : k ≠ 36) (c20 : k ≠ 20)
        (c18 : k ≠ 18) (c30 : k ≠ 30) (c31 : k ≠ 31) : u.reg k = s.reg k :=
      (regs k c37 c36 c20).trans (held k c18 c30 c31)
    have copied (b f) (h : b ≠ a ∨ f ≠ 4) : read u.heap b f = read s.heap b f :=
      (frame b f h).trans (hv ▸ rfl)
    have safe (b f) (h : f ≠ 4) := copied b f (.inr h)
    obtain ⟨t,rest,finalKeys,finalHead,finalLinks,finalFrame,ports⟩ := ih u acc'
      (fun r hr => order r (.tail _ hr)) (stream_copy safe stream.2.2) distinct
      ((saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans left)
      ((saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans right)
      ((saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans nil_)
      ((saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero)
      (fun c h => guard_copy safe (lv c h)) (fun c h => guard_copy safe (rv c h))
      newHead newLinks cur' (by rw [cur'];exact flag')
    have sizeV : v.size = s.size := congrArg (fun h => h.keys.card) hv
    have sizeU : u.size = s.size := (congrArg Finset.card keys).trans sizeV
    have call := Routine.seq_runs 5 gate (Script.sound nextRow 5 step).1
    have cost : nextRow.cost ≤ 14 := by decide
    have one := Routine.while_step go call rest
    refine ⟨t,one.mono (by simp [Nat.mul_add];omega) (by simp [sizeV,sizeU]),finalKeys.trans (keys.trans (hv ▸ rfl)),?_,?_,?_,?_⟩
    · by_cases b : target I d p L post edge q.2 <;> simpa [b,acc',enqueue,take,List.append_assoc,a] using finalHead
    · by_cases b : target I d p L post edge q.2 <;> simpa [b,acc',enqueue,take,List.append_assoc,a] using finalLinks
    · intro b f hf
      rcases hf with miss|field
      · have no : b ≠ a ∧ b ∉ cs.map Prod.fst := by simpa [a] using miss
        exact (finalFrame _ _ (.inl no.2)).trans (copied _ _ (.inl no.1))
      · exact (finalFrame _ _ (.inr field)).trans (safe _ _ field)
    · intro k member
      apply (ports k member).trans
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> apply saved <;> decide

/-- Scan an addressed candidate stream of either orientation. Register 20
is the head of the accepted work list, which can be passed on to the other
orientation. Each candidate costs at most 40 instructions, and the entire
pass allocates no heap records. -/
theorem filter_rows (legal : LegalReplace I d p L) (gone : p ∉ (I.replace d p L).points)
    (cut : I.visible = pre ++ p :: post) (edge : Tagged → Point × Point) (rev : Bool)
    (lo hi : Option Cell) (lg : lo.map Cell.point = pre.getLast?) (rg : hi.map Cell.point = post.head?)
    (cs : List (ℕ × Tagged)) (s : Mem) (acc : List ℕ)
    (order : ∀ q ∈ cs, mirrored q.2.tag = rev ∧ Assigned (I.replace d p L) q.2 (edge q.2))
    (stream : Incidence.Stream s.heap (EventPacket.slots rev cs)) (unique : (cs.map Prod.fst ++ acc).Nodup)
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    (head_ : s.reg 20 = nextAt acc .nil) (links : Links s.heap 4 acc .nil)
    (cursor : s.reg 36 = Incidence.head (EventPacket.slots rev cs)) :
    let accepted := cs.filter (fun q => Needed I (I.replace d p L) post (edge q.2))
    let output := (accepted.map Prod.fst).reverse ++ acc
    ∃ t, (program rev).Runs s t (40 * cs.length + 4) s.size ∧ t.heap.keys = s.heap.keys ∧
      t.reg 20 = nextAt output .nil ∧ Links t.heap 4 output .nil ∧
      (∀ a f, a ∉ cs.map Prod.fst ∨ f ≠ 4 → read t.heap a f = read s.heap a f) ∧ Ports s t := by
  let v := s.put 37 (.scalar (if s.reg 36 = s.reg 5 then 0 else 1))
  have first := (testCursor.sound 5 (tested s)).1
  obtain ⟨t,walk,keys,head',linked,kept,ports⟩ := loop legal gone cut edge rev lo hi lg rg cs v acc order stream unique
    left right nil_ zero lv rv head_ links cursor (by simp [v,Store.put,Function.update,nil_])
  refine ⟨t,(Routine.seq_runs 5 first walk).mono ?_ (max_self _).le,keys,head',linked,kept,?_⟩
  · change 2 + 1 + (40 * cs.length + 1) ≤ _
    omega
  · intro k hk
    apply (ports k hk).trans
    apply Function.update_of_ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide

def both : Routine R F :=
  .seq 5 (program false) (.seq 5 ((assign (.copy 38 36) : Code).code 5) (program true))

def partner (J : Inputs) (z : Tagged) : Point × Point :=
  if h : ∃ e, Assigned J z e then h.choose else (0,0)

theorem partner_spec {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    {z : Tagged} (issued : z ∈ J.eventSet) : Assigned J z (partner J z) := by
  have yes : ∃ e, Assigned J z e := (Tagged.unique_bridge gp ex (((eventSet_spec ok gp ex).1 z).mp issued)).exists
  simpa [partner,yes] using yes.choose_spec

private def selected (I J : Inputs) (post : List Point) (cs : Candidates) :=
  ((cs.filter (fun q => Needed I J post (partner J q.2))).map Prod.fst).reverse

/-- Given the two addressed streams of distinct requests, build the complete
tagged search queue. Every required edge which lacks a queued partner is a
horizontal gap. The source streams, their partner links, and the set of
live records are preserved. -/
theorem scheduled_queue (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p ∉ (I.replace d p L).points)
    (cut : I.visible = pre ++ p :: post) (oldGP : GeneralPosition I.points)
    (gp : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (lo hi : Option Cell) (lg : lo.map Cell.point = pre.getLast?) (rg : hi.map Cell.point = post.head?)
    (forward backward : List (ℕ × Tagged)) (s : Mem)
    (forwardTags : ∀ q ∈ forward, mirrored q.2.tag = false)
    (backwardTags : ∀ q ∈ backward, mirrored q.2.tag = true)
    (frows : Incidence.Stream s.heap (EventPacket.slots false forward))
    (brows : Incidence.Stream s.heap (EventPacket.slots true backward))
    (labels : ((forward ++ backward).map Prod.snd).toFinset = requests I (I.replace d p L) p)
    (distinct : ((forward ++ backward).map Prod.snd).Nodup) (unique : ((forward ++ backward).map Prod.fst).Nodup)
    (left : s.reg 1 = word lo) (right : s.reg 3 = word hi) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    (empty : s.reg 20 = .nil) (startF : s.reg 36 = Incidence.head (EventPacket.slots false forward))
    (startB : s.reg 38 = Incidence.head (EventPacket.slots true backward)) :
    let J := I.replace d p L
    ∃ t ids, both.Runs s t (80 * L.length + 811) s.size ∧ t.heap.keys = s.heap.keys ∧
      ids.Nodup ∧ t.reg 20 = nextAt ids .nil ∧ Links t.heap 4 ids .nil ∧
      (∀ i, i ∈ ids ↔ ∃ z, (i,z) ∈ forward ++ backward ∧ ∃ e, Assigned J z e ∧ Needed I J post e) ∧
      (∀ e, Needed I J post e → (∃ i ∈ ids, ∃ z, (i,z) ∈ forward ++ backward ∧ Assigned J z e) ∨
        Gap J.left.toFinset J.right.toFinset e ∨ Gap J.right.toFinset J.left.toFinset e) ∧
      ∀ a f, a ∉ (forward ++ backward).map Prod.fst ∨ f ≠ 4 → read t.heap a f = read s.heap a f := by
  let J := I.replace d p L
  have issued {q} (h : q ∈ forward ++ backward) : q.2 ∈ J.eventSet := by
    have m : q.2 ∈ requests I J p := labels ▸ List.mem_toFinset.mpr (List.mem_map_of_mem h)
    rcases Finset.mem_union.mp m with new_ | kept
    · exact (Finset.mem_sdiff.mp new_).1
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp kept).1).2
  have assigned {q} (h : q ∈ forward ++ backward) := partner_spec legal.result gp ex' (issued h)
  let fs := selected I J post forward
  let bs := selected I J post backward
  have nd := List.nodup_append.mp (List.map_append ▸ unique)
  obtain ⟨v,first,keys,head_,links,frame,ports⟩ := filter_rows legal gone cut (partner J) false lo hi lg rg
    forward s [] (fun q h => ⟨forwardTags q h,assigned (List.mem_append_left _ h)⟩)
    frows (by simpa using nd.1) left right nil_ zero lv rv empty trivial startF
  have hd : v.reg 20 = nextAt fs .nil := by simpa [fs,selected] using head_
  have lk : Links v.heap 4 fs .nil := by simpa [fs,selected] using links
  let w := v.put 36 (v.reg 38)
  have sw : (assign (.copy 38 36) : Code).exec v = some w := rfl
  have safe (b f) (h : f ≠ 4) := frame b f (.inr h)
  have chosen (cs : Candidates) : ((cs.filter (fun q => Needed I J post (partner J q.2))).map Prod.fst).Sublist (cs.map Prod.fst) :=
    (List.filter_sublist ..).map Prod.fst
  have sub (cs : Candidates) {i} (hi : i ∈ selected I J post cs) : i ∈ cs.map Prod.fst :=
    (chosen cs).subset (List.mem_reverse.mp hi)
  have fsNd : fs.Nodup := List.nodup_reverse.mpr ((chosen forward).nodup nd.1)
  have bsNd : bs.Nodup := List.nodup_reverse.mpr ((chosen backward).nodup nd.2.1)
  have nextNd : (backward.map Prod.fst ++ fs).Nodup := List.nodup_append.mpr
    ⟨nd.2.1,fsNd,fun i b j f => (nd.2.2 j (sub forward f) i b).symm⟩
  have bothNd : (bs ++ fs).Nodup := List.nodup_append.mpr
    ⟨bsNd,fsNd,fun i b j f => (nd.2.2 j (sub forward f) i (sub backward b)).symm⟩
  obtain ⟨t,last,keys',hd',lk',frame',_⟩ := filter_rows legal gone cut (partner J) true lo hi lg rg
    backward w fs (fun q h => ⟨backwardTags q h,assigned (List.mem_append_right _ h)⟩)
    (stream_copy safe brows) nextNd ((ports 1 (by decide)).trans left) ((ports 3 (by decide)).trans right)
    ((ports 5 (by decide)).trans nil_) ((ports 19 (by decide)).trans zero)
    (fun c h => guard_copy safe (lv c h)) (fun c h => guard_copy safe (rv c h)) hd lk
    ((ports 38 (by decide)).trans startB)
  have count : forward.length + backward.length ≤ 2 * L.length + 20 := by
    have bound := requests_card ok legal oldGP gp ex ex'
    rwa [← labels,List.toFinset_card_of_nodup distinct,List.length_map,List.length_append] at bound
  have size : v.size = s.size := congrArg Finset.card keys
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (Script.sound _ 5 sw).1 last)
  have cert (cs : Candidates) (i : ℕ) : i ∈ selected I J post cs ↔ ∃ z, (i,z) ∈ cs ∧ Needed I J post (partner J z) := by
    simp only [selected,List.mem_reverse,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a,z⟩,⟨hz,need⟩,rfl⟩
      exact ⟨z,hz,need⟩
    · rintro ⟨z,hz,need⟩
      exact ⟨(i,z),⟨hz,need⟩,rfl⟩
  have contains (i : ℕ) : i ∈ bs ++ fs ↔ ∃ z, (i,z) ∈ forward ++ backward ∧ Needed I J post (partner J z) := by
    simp only [List.mem_append,bs,fs,cert]
    constructor
    · rintro (⟨z,h,n⟩ | ⟨z,h,n⟩)
      · exact ⟨z,.inr h,n⟩
      · exact ⟨z,.inl h,n⟩
    · rintro ⟨z,h|h,n⟩
      · exact .inr ⟨z,h,n⟩
      · exact .inl ⟨z,h,n⟩
  have eqPartner {z e} (found : Assigned J z e) (i : ℕ) (hm : (i,z) ∈ forward ++ backward) : e = partner J z :=
    event_edge_unique upperVertex_x_injective found.1 (assigned hm).1 z.tag found.2.1 (assigned hm).2.1
  refine ⟨t,bs ++ fs,run.mono ?_ ?_,keys'.trans keys,bothNd,hd',lk',?_,?_,?_⟩
  · change 40 * forward.length + 4 + 1 + (1 + 1 + (40 * backward.length + 4)) ≤ _
    omega
  · change max s.size (max v.size v.size) ≤ s.size
    simp [size]
  · intro i
    rw [contains]
    constructor
    · rintro ⟨z,member,need⟩
      exact ⟨z,member,_,assigned member,need⟩
    · rintro ⟨z,member,e,found,need⟩
      exact ⟨z,member,eqPartner found i member ▸ need⟩
  · intro e need
    rcases scheduled_coverage ok legal gone cut oldGP gp ex ex' need with ⟨z,hz,found⟩ | gap
    · obtain ⟨⟨i,tag⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (labels ▸ hz))
      exact .inl ⟨i,(contains i).mpr ⟨tag,mem,eqPartner found i mem ▸ need⟩,tag,mem,found⟩
    · exact .inr gap
  · intro a f safe_
    rcases safe_ with absent | other
    · simp only [List.map_append,List.mem_append,not_or] at absent
      exact (frame' _ _ (.inl absent.2)).trans (frame _ _ (.inl absent.1))
    · exact (frame' _ _ (.inr other)).trans (safe _ _ other)

end DCH.Merger.Physical.BridgeCode.RequestQueue
