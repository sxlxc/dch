module

public import DCH.Merger.Machine.BridgeTest
public import DCH.Merger.BypassTable

/-! The at most twelve directed bypasses of one replacement, stored in
private linked records. The search reads these records by pointer and
never searches a source list for a target address. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code
open scoped Classical

structure Arc where
  row : ℕ
  source : ℕ
  destination : Cell

abbrev Arc.target (a : Arc) := a.destination.addr

def firstArc (as : List Arc) : Word := (as.head?.map (fun a => Word.ptr a.row)).getD .nil

def targetOf (i : ℕ) : List Arc → Word
  | [] => .nil
  | a::as => if a.source=i then .ptr a.target else targetOf i as

inductive Directory (h : Storage) : List Arc → Prop where
  | nil : Directory h []
  | cons (a : Arc) (as : List Arc) (source : read h a.row 0=some (.ptr a.source))
      (target : read h a.row 1=some (.ptr a.target)) (next : read h a.row 2=some (firstArc as))
      (payload : SourceSplice.HasPayload h a.destination) (tail : Directory h as) : Directory h (a::as)

def targetCell (i : ℕ) : List Arc → Option Cell
  | [] => none
  | a::as => if a.source=i then some a.destination else targetCell i as

theorem target_word (i : ℕ) (as : List Arc) : targetOf i as=word (targetCell i as) := by
  induction as with
  | nil => rfl
  | cons a as ih => by_cases hit : a.source=i <;> simp [targetOf,targetCell,hit,word,ih]

theorem Directory.target_cell {h as i c} (D : Directory h as) (hit : targetCell i as=some c) : SourceSplice.HasPayload h c := by
  induction D with
  | nil => contradiction
  | cons a as _ _ _ payload _ ih =>
    by_cases same : a.source=i
    · simpa [←Option.some.inj (show some a.destination=some c by simpa [targetCell,same] using hit)] using payload
    · exact ih (by simpa [targetCell,same] using hit)

def probe (cursor : Reg) : ℕ→Code
  | 0 => assign (.clear 29)
  | n+1 => .branch (.equal 28 5) (assign (.clear 29))
      (.seq (load 28 0 29) (.branch (.equal 29 cursor) (load 28 1 29)
        (.seq (load 28 2 28) (probe cursor n))))

theorem read_exec {s : Mem} {b d : Reg} {f : Fin 9} {i x} (base : s.reg b=.ptr i)
    (field : read s.heap i f=some x) : (load b f d).exec s=some (s.put d x) := by
  obtain ⟨row,lk,eq⟩ := fetch field
  simp [load,Script.exec,Atom.exec,base,lk,eq]

theorem probe_exec (cursor : Reg) (n : ℕ) {s : Mem} {as : List Arc} {i : ℕ}
    (typed : Directory s.heap as) (fits : as.length ≤ n) (curr : s.reg cursor=.ptr i)
    (keep28 : cursor≠28) (keep29 : cursor≠29) (nil_ : s.reg 5=.nil) (head_ : s.reg 28=firstArc as) :
    ∃ t,(probe cursor n).exec s=some t ∧ t.heap=s.heap ∧ t.reg 29=targetOf i as ∧
      ∀ k,k≠28 → k≠29 → t.reg k=s.reg k := by
  induction n generalizing s as with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : as.length=0)
    exact ⟨_,rfl,rfl,by simp [Store.put,targetOf],fun _ _ ne => Function.update_of_ne ne ..⟩
  | succ n ih =>
    cases typed with
    | nil =>
      simp only [firstArc,List.head?_nil,Option.map_none,Option.getD_none] at head_
      refine ⟨s.put 29 .nil,?_,rfl,by simp [targetOf,Store.put],fun _ _ ne => Function.update_of_ne ne ..⟩
      simp [probe,Script.exec,Comparison.target,head_,nil_,assign,Atom.exec,Assignment.eval]
    | cons a as source target next _ tail =>
      have head : s.reg 28=.ptr a.row := head_
      let m := s.put 29 (.ptr a.source)
      have get : (load 28 0 29).exec s=some m := read_exec head source
      have mh : m.reg 28=.ptr a.row := head
      have mc : m.reg cursor=.ptr i := (Function.update_of_ne keep29 ..).trans curr
      by_cases found : a.source=i
      · have src : m.reg 29=m.reg cursor := by rw [mc];simp [m,Store.put,found]
        have rt := read_exec (d:=29) mh target
        refine ⟨m.put 29 (.ptr a.target),?_,rfl,by simp [targetOf,found,Store.put],fun k _ ne => (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)⟩
        simp [probe,Script.exec,Comparison.target,head,nil_,get,src,rt]
      · have src : m.reg 29≠m.reg cursor := by rw [mc];simp [m,Store.put,found]
        let u := m.put 28 (firstArc as)
        have link : (load 28 2 28).exec m=some u := read_exec mh next
        have uc : u.reg cursor=.ptr i := (Function.update_of_ne keep28 ..).trans mc
        obtain ⟨t,walk,heap,out,save⟩ := ih (s:=u) tail (by simpa using fits) uc nil_ (by simp [u,Store.put])
        refine ⟨t,?_,heap,by simpa [targetOf,found] using out,?_⟩
        · simp [probe,Script.exec,Comparison.target,head,nil_,get,src,link,walk]
        · intro k n28 n29
          exact (save k n28 n29).trans ((Function.update_of_ne n28 ..).trans (Function.update_of_ne n29 ..))

def lookupDir (cursor head : Reg) : Code := .seq (assign (.copy head 28)) (probe cursor 12)

theorem lookupDir_exec {s : Mem} {as : List Arc} {i : ℕ} {cursor head : Reg}
    (typed : Directory s.heap as) (fits : as.length ≤ 12) (curr : s.reg cursor=.ptr i)
    (n28 : cursor≠28) (n29 : cursor≠29) (nil_ : s.reg 5=.nil) (start : s.reg head=firstArc as) :
    ∃ t,(lookupDir cursor head).exec s=some t ∧ t.heap=s.heap ∧ t.reg 29=targetOf i as ∧
      ∀ k,k≠28 → k≠29 → t.reg k=s.reg k := by
  let m := s.put 28 (s.reg head)
  obtain ⟨t,out,heap,res,held⟩ := probe_exec cursor 12 (s:=m) typed fits ((Function.update_of_ne n28 ..).trans curr)
    n28 n29 nil_ (by simpa [m,Store.put] using start)
  refine ⟨t,?_,heap,res,fun k a b => (held k a b).trans (Function.update_of_ne a ..)⟩
  simpa [lookupDir,Script.exec,assign,Atom.exec,Assignment.eval,m] using out

end DCH.Merger.Physical.BridgeCode
