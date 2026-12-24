module

public import DCH.Merger.Machine.SharedPartnerFields
public import DCH.Merger.Machine.CertificateCrossingRow
import Mathlib.Tactic

/-! Inspect all four endpoint pairs in the native proposal layout. A null
field denotes a synthetic clipped endpoint. The four optional probes are
a single fixed straight-line routine with a constant instruction bound. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode
open scoped Classical

def Ends.atEnd (e : Ends) (high : Bool) := if high then e.hi else e.lo
def endpointField (other high : Bool) : Fin 9 := if other then (if high then 6 else 5) else (if high then 3 else 2)

def Row.link (r : Row) (other high : Bool) := (if other then r.right else r.left).atEnd high

structure Stored (h : Storage) (id : ℕ) (r : Row) : Prop where
  link : ∀ side high,read h id (endpointField side high)=some (word (r.link side high))
  data : ∀ side high c,c∈r.link side high → HasPayload h c

theorem marked_payload (h : Storage) (pairs : List (Cell×Cell)) {c : Cell} (old : HasPayload h c) :
    HasPayload (markAll h pairs) c := by
  refine ⟨(markAll_frame _ _ _ _ (.inl (by decide))).trans old.1,base_copy old.2 ?_⟩
  intro f hf;exact markAll_frame _ _ _ _ (.inl (by rcases hf with rfl|rfl <;> decide))

theorem Stored.lift {h id r} (s : Stored h id r) (pairs : List (Cell×Cell)) (apart : ∀ab∈pairs,ab.1.addr≠id) :
    Stored (markAll h pairs) id r := ⟨fun a b => (markAll_frame _ _ _ _ (.inr apart)).trans (s.link a b),
      fun a b z m => marked_payload _ _ (s.data a b z m)⟩

def part (v : SpliceView) (r : Row) (a b : Bool) : List (Cell×Cell) :=
  ((r.link false a).toList.flatMap fun x => (r.link true b).toList.map (x,·)).filter (fun xy =>
    inPacket v xy.1.point.1 && decide (xy.1.point=xy.2.point))

def probe (a b : Bool) : Code :=
  .seq (load 26 (endpointField false a) 70) <| .seq (load 26 (endpointField true b) 71) <|
    .branch (.equal 70 5) .skip (.branch (.equal 71 5) .skip markPair)

abbrev reserved (i : Reg) : Prop := i∉[18,30,31,32,33,70,71]

structure Borders (s : Mem) (v : SpliceView) (lo hi : Option Cell) : Prop where
  left : s.reg 7=word lo
  right : s.reg 8=word hi
  zero : s.reg 5=.nil
  lower : lo.map Cell.point=v.leftEnd
  upper : hi.map Cell.point=v.rightEnd
  a : ∀c∈lo,HasPayload s.heap c
  b : ∀c∈hi,HasPayload s.heap c

theorem Borders.lift {s t v lo hi} (initial : Borders s v lo hi) (pairs : List (Cell×Cell)) (h : t.heap=markAll s.heap pairs)
    (held : ∀i,reserved i → t.reg i=s.reg i) : Borders t v lo hi :=
  ⟨(held 7 (by decide)).trans initial.left,(held 8 (by decide)).trans initial.right,(held 5 (by decide)).trans initial.zero,
    initial.lower,initial.upper,fun c hm => h ▸ marked_payload _ _ (initial.a c hm),fun c hm => h ▸ marked_payload _ _ (initial.b c hm)⟩

theorem probe_exec (s : Mem) {id v lo hi r} (bd : Borders s v lo hi) (src : Stored s.heap id r)
    (ptr : s.reg 26=.ptr id) (a b : Bool) :
    ∃ t,(probe a b).exec s=some t ∧ t.heap=markAll s.heap (part v r a b) ∧ ∀i,reserved i → t.reg i=s.reg i := by
  let L := r.link false a
  let R := r.link true b
  let k := s.put 70 (word L)
  let u := k.put 71 (word R)
  have left : (load 26 (endpointField false a) 70 : Code).exec s=some k := read_exec ptr (src.link false a)
  have right : (load 26 (endpointField true b) 71 : Code).exec k=some u := read_exec (s:=k) (show k.reg 26=.ptr id from ptr) (src.link true b)
  have zero : u.reg 5=.nil := bd.zero
  have lp : u.reg 70=word L := rfl
  have rp : u.reg 71=word R := rfl
  have saved (i : Reg) (off : reserved i) : u.reg i=s.reg i := by
    simp only [reserved,List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    simp [u,k,Store.put,off.2.2.2.2.2.1,off.2.2.2.2.2.2]
  cases ll : L with
  | none =>
    exact ⟨u,by simp [probe,Script.exec,left,right,Comparison.target,lp,ll,word,zero],
      by simp [part,←show L=r.link false a from rfl,ll,markAll,u,k,Store.put],saved⟩
  | some x =>
    cases rr : R with
    | none =>
      exact ⟨u,by simp [probe,Script.exec,left,right,Comparison.target,lp,ll,rp,rr,word,zero],
        by simp [part,←show L=r.link false a from rfl,←show R=r.link true b from rfl,ll,rr,markAll,u,k,Store.put],saved⟩
    | some y =>
      obtain ⟨t,exec,heap,reg⟩ := mark_exec u v (by simpa [ll,word] using lp) (by simpa [rr,word] using rp)
        (src.data false a x ll) (src.data true b y rr) bd.left bd.right zero bd.lower bd.upper bd.a bd.b
      refine ⟨t,by simp only [probe,Script.exec,left,right,Option.bind_some,Comparison.target,lp,rp,ll,rr,word,Option.map_some,
        Option.getD_some,zero,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte,exec],?_,?_⟩
      · rw [heap]
        simp only [part,←show L=r.link false a from rfl,←show R=r.link true b from rfl,ll,rr,Option.toList_some,
          List.flatMap_cons,List.map_cons,List.map_nil,List.flatMap_nil,List.append_nil,List.filter_cons,List.filter_nil]
        have check : (inPacket v x.point.1 && decide (x.point=y.point))=true ↔ v.InEdit x.point.1 ∧ x.point=y.point := by
          simp only [Bool.and_eq_true_iff,inPacket_spec,decide_eq_true_eq]
        by_cases yes : v.InEdit x.point.1 ∧ x.point=y.point
        · rw [ite_eq_left yes,ite_eq_left (check.mpr yes)];rfl
        · rw [ite_eq_right yes,ite_eq_right (check.not.mpr yes)];rfl
      · intro i good
        have tiny : i∉([18,30,31,32,33] : List Reg) := fun bad => good (by simp only [reserved,List.mem_cons,List.not_mem_nil,or_false] at *;tauto)
        exact (reg i tiny).trans (saved i good)

def choices : List (Bool×Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem parts (v : SpliceView) (r : Row) : choices.flatMap (fun p => part v r p.1 p.2)=r.jobs v := by
  obtain ⟨m,⟨l₀,l₁⟩,⟨r₀,r₁⟩⟩ := r
  cases l₀ <;> cases l₁ <;> cases r₀ <;> cases r₁ <;>
    simp [choices,part,Row.jobs,Row.pairs,Ends.cells,Row.link,Ends.atEnd]
  all_goals simp only [←List.filter_append,List.cons_append,List.nil_append]

def probes : List (Bool×Bool) → Code
  | [] => .skip
  | (a,b)::rest => .seq (probe a b) (probes rest)

theorem probe_list (s : Mem) (qs : List (Bool×Bool)) {id v lo hi r} (bd : Borders s v lo hi) (src : Stored s.heap id r)
    (ptr : s.reg 26=.ptr id) (apart : ∀b c,c∈r.link false b → c.addr≠id) :
    ∃ t,(probes qs).exec s=some t ∧ t.heap=markAll s.heap (qs.flatMap (fun p => part v r p.1 p.2)) ∧
      ∀i,reserved i → t.reg i=s.reg i := by
  induction qs generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨u,one,heap,saved⟩ := probe_exec s bd src ptr q.1 q.2
    have sep (e) (m : e∈part v r q.1 q.2) : e.1.addr≠id := by
      obtain ⟨a,am,n⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp n
      exact apart q.1 a (Option.mem_toList.mp am)
    obtain ⟨t,rest,final_,other⟩ := ih u (bd.lift _ heap saved) (heap ▸ src.lift _ sep) ((saved 26 (by decide)).trans ptr)
    refine ⟨t,by simp only [probes,Script.exec,one,Option.bind_some,rest],?_,fun i good => (other i good).trans (saved i good)⟩
    rw [List.flatMap_cons,markAll_suffix,final_,heap]

theorem row_runs (s : Mem) {id v lo hi r} (bd : Borders s v lo hi) (src : Stored s.heap id r)
    (ptr : s.reg 26=.ptr id) (apart : ∀b c,c∈r.link false b → c.addr≠id) :
    ∃ t,((probes choices).code 5).Runs s t (probes choices).cost s.size ∧ t.heap=markAll s.heap (r.jobs v) ∧
      ∀i,reserved i → t.reg i=s.reg i := by
  obtain ⟨t,exec,heap,keep⟩ := probe_list s choices bd src ptr apart
  exact ⟨t,((probes choices).sound 5 exec).1,by rwa [parts] at heap,keep⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
