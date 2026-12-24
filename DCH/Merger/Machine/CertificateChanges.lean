module

public import DCH.Merger.Machine.CertificateDifference
public import DCH.Merger.CertificateColumns

/-! Extract both changed-row queues from the local equality handles
in one native call. Each side may repeat a shared boundary. Rows common
to the two input streams can be aliased safely. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice RequestQueue Overlay CertificateEventDelta
open scoped Classical

def changed (xs ys : List Row) := (minus (uniqueRows xs) ys).reverse
def addresses (xs : List Row) := xs.map Prod.fst

private theorem unique_columns (xs : List Row) (k : ℝ) : k∈(uniqueRows xs).map Prod.snd ↔ k∈xs.map Prod.snd := by
  induction xs with
  | nil => simp [uniqueRows]
  | cons x xs ih =>
    cases rep : repeated x xs with
    | false => simp [uniqueRows,rep,ih]
    | true =>
      have hit : x.2∈xs.map Prod.snd := by
        cases xs with
        | nil => simp [repeated] at rep
        | cons y ys => exact List.mem_cons.mpr (.inl (by simpa [repeated] using rep))
      simp only [uniqueRows,rep,ite_true,List.map_cons,List.mem_cons,ih]
      grind

private theorem unique_order (xs : List Row) (ord : Ordered xs) : (uniqueRows xs).Pairwise (fun a b => a.2<b.2) := by
  induction xs with
  | nil => simp [uniqueRows]
  | cons x xs ih =>
    have tail := ih (List.pairwise_cons.mp ord).2
    cases rep : repeated x xs with
    | true => simpa [uniqueRows,rep] using tail
    | false =>
      simp only [uniqueRows,rep,Bool.false_eq_true,ite_false,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro z hz
      have inTail := (unique_sublist xs).subset hz
      cases xs with
      | nil => cases inTail
      | cons y ys =>
        have lt := lt_of_le_of_ne ((List.pairwise_cons.mp ord).1 y List.mem_cons_self) (by simpa [repeated] using rep)
        rcases List.mem_cons.mp inTail with rfl|m
        · exact lt
        · exact lt.trans_le ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 z m)

theorem sublist_minus (xs ys : List Row) : (minus xs ys).Sublist xs := by
  fun_induction minus xs ys with
  | case1 => exact .slnil
  | case2 => rfl
  | case3 _ _ _ _ _ ih => exact ih.cons_cons _
  | case4 _ _ _ _ _ _ ih => exact ih
  | case5 _ _ _ _ _ _ ih => exact ih.cons _

theorem changed_columns (xs ys : List Row) (ox : Ordered xs) (oy : Ordered ys) :
    ((changed xs ys).map Prod.snd).Nodup ∧
    ∀ k, k∈(changed xs ys).map Prod.snd ↔ k∈xs.map Prod.snd ∧ k∉ys.map Prod.snd := by
  have strict := (unique_order xs ox).sublist (sublist_minus (uniqueRows xs) ys)
  have nd : ((minus (uniqueRows xs) ys).map Prod.snd).Nodup :=
    List.pairwise_map.mpr (strict.imp (fun h => h.ne))
  refine ⟨by simpa [changed] using nd,?_⟩
  intro k
  simp only [changed,List.map_reverse,List.mem_reverse,List.mem_map,minus_mem _ _ (ox.sublist (unique_sublist xs)) oy]
  have eq := unique_columns xs k
  simp only [List.mem_map] at eq
  constructor
  · rintro ⟨x,⟨mem,away⟩,rfl⟩
    exact ⟨eq.mp ⟨x,mem,rfl⟩,fun ⟨y,m,h⟩ => away y m h.symm⟩
  · rintro ⟨was,away⟩
    obtain ⟨x,m,rfl⟩ := eq.mpr was
    exact ⟨x,⟨m,fun y hy h => away ⟨y,hy,h.symm⟩⟩,rfl⟩

def save : Code := .seq (assign (.copy 36 40)) (.seq (assign (.copy 38 41)) (assign (.clear 20)))
def turn : Code := .seq (assign (.copy 20 42)) (.seq (assign (.copy 40 38)) (.seq (assign (.copy 41 36)) (assign (.clear 20))))
def both : Routine R F := .seq 5 (save.code 5) (.seq 5 program (.seq 5 (turn.code 5) program))

theorem both_run (s : Mem) (xs ys : List Row) (ox : Ordered xs) (oy : Ordered ys)
    (front : Stream s.heap xs) (other : Stream s.heap ys)
    (nd : (addresses xs).Nodup) (nd' : (addresses ys).Nodup)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (cur : s.reg 36=Incidence.head xs) (opp : s.reg 38=Incidence.head ys) :
    ∃ t, both.Runs s t (2*(tick.cost+2)*(xs.length+ys.length)+23) s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 42=nextAt (addresses (changed xs ys)) .nil ∧ Links t.heap 4 (addresses (changed xs ys)) .nil ∧
      t.reg 20=nextAt (addresses (changed ys xs)) .nil ∧ Links t.heap 4 (addresses (changed ys xs)) .nil ∧
      (∀ a f, f≠4 → read t.heap a f=read s.heap a f) ∧ t.reg 5=s.reg 5 ∧ t.reg 19=s.reg 19 ∧ t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧
      (∀a f,a∉addresses xs → a∉addresses ys → read t.heap a f=read s.heap a f) ∧
      ∀j : Reg,j∉[18,20,30,31,36,37,38,40,41,42] → t.reg j=s.reg j := by
  let u := ((s.put 40 (s.reg 36)).put 41 (s.reg 38)).put 20 .nil
  have start : save.exec s=some u := rfl
  obtain ⟨v,old,vkeys,head_,links,regs,frame,_⟩ := run u xs ys ox oy front other nd nil_ zero cur opp rfl
  let w := (((v.put 42 (v.reg 20)).put 38 (v.reg 40)).put 36 (v.reg 41)).put 20 .nil
  have swap : turn.exec v=some w := rfl
  have fh (k : Reg) (safe : k∉[18,20,30,31,36,37,38]) : v.reg k=u.reg k := regs k safe
  have vs : v.size=s.size := congrArg Finset.card vkeys
  have same (a f) (h : f≠4) := frame a f (.inr h)
  obtain ⟨t,new_,tkeys,head',links',regs',frame',_⟩ := run w ys xs oy ox
    (Stream.copy same other) (Stream.copy same front) nd'
    ((fh 5 (by decide)).trans nil_) ((fh 19 (by decide)).trans zero)
    (show w.reg 36=Incidence.head ys by simp [w,Store.put,fh 41 (by decide),u,opp])
    (show w.reg 38=Incidence.head xs by simp [w,Store.put,fh 40 (by decide),u,cur]) rfl
  have exec := Routine.seq_runs 5 (Script.sound _ 5 start).1 (Routine.seq_runs 5 old (Routine.seq_runs 5 (Script.sound _ 5 swap).1 new_))
  have untouched (a) (mem : a∈(minus (uniqueRows xs) ys).map Prod.fst) : a∉ys.map Prod.fst := by
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ux,no⟩ := (minus_mem _ _ (ox.sublist (unique_sublist xs)) oy x).mp m
    rintro hit
    obtain ⟨y,my,eq⟩ := List.mem_map.mp hit
    exact no y my ((front.column ((unique_sublist xs).subset ux)).unique (other.column my) eq.symm)
  have saved : Links t.heap 4 ((minus (uniqueRows xs) ys).map Prod.fst).reverse .nil :=
    links.copy (fun a m => frame' a 4 (.inl (untouched a (List.mem_reverse.mp m))))
  refine ⟨t,exec.mono ?_ (by change max s.size (max s.size (max v.size v.size)) ≤ s.size; simp [vs]),
    tkeys.trans vkeys,?_,by simpa [addresses,changed] using saved,by simpa [addresses,changed] using head',
    by simpa [addresses,changed] using links',fun a f h => (frame' a f (.inr h)).trans (same a f h),
    (regs' 5 (by decide)).trans (fh 5 (by decide)),(regs' 19 (by decide)).trans (fh 19 (by decide)),
    (regs' 0 (by decide)).trans (fh 0 (by decide)),(regs' 3 (by decide)).trans (fh 3 (by decide)),fun a f old_ new_ => (frame' a f (.inl new_)).trans (frame a f (.inl old_)),?_⟩
  · change 5+1+((_+4)+1+(7+1+(_+4))) ≤ _
    ring_nf; omega
  · rw [regs' 42 (by decide)]
    simpa [w,addresses,changed,Store.put] using head_
  · intro j ne
    have safe_ : j∉[18,20,30,31,36,37,38] := by simp_all
    rw [regs' j safe_]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [w,u,Store.put,ne,regs j safe_]

end DCH.Merger.Physical.BridgeCode.CertificateDifference
