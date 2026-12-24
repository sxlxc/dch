module

public import DCH.Merger.Machine.GuardPartnerWindow
public import DCH.Merger.Machine.LostEqualityFacing
public import DCH.Merger.LostEqualityPartners
import Mathlib.Tactic

/-! The left lost equality was saved by Capture. Its field three points
to the right endpoint of the opposite edge. The old reversed-streak
certificate proves that no new shared point can precede that source
shell, including when some fresh packet columns precede the equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GuardPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode SharedHandle Alignment Creation Register Overlay TwoSource ContactPartners
open CertificateDifference Historical LostEquality Set
open scoped Classical

def startSaved : Code := .seq (load 50 3 121) (assignments [.copy 29 120,.clear 122])
def savedWindow : Routine R F := .seq 5 (startSaved.code 5) (RegisterMap.program scanner layout)
def savedSource (d : Bool) : Routine R F := .seq 5 savedWindow (callSource d)

variable {base : Memory} {I : Inputs} {dir lh rh : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {p : Point}
  {L : List Point} {xs : List Cell} {pkt : List (Point × ℕ)} {G : Finset Shortcut}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side (Inputs.replace I d p (List.map Cell.point xs)) d)
local notation "End" => SiteEnd S V G
local notation "E" => EdgeEquality S V G

theorem mark_saved (s : Mem)
    (input : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir lh rh A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    {table : CandidateTable S} {a b : End} (archive : Sites table a b)
    (faces : E→Option (Point × Point)) (indexed : ∀e,Facing e (faces e))
    {v : SpliceView} (edit : v.Valid V T) (fresh : v.fresh=xs.map Cell.point) {l r}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V))
    {e : E} (lost_ : (⟨v.old,false,e⟩ : Entry _)∈LostEquality.rows faces archive)
    (prop : Proposal) (inc : IncidentEdges e prop) (source : prop.b∈cells (!d) A B)
    (row : prop.Stored s.heap) (saved : s.reg 50=.ptr prop.row) :
    ∃ t pre visited tail,savedWindow.Runs s t (startSaved.cost+1+(16*xs.length+6*visited.length+1)) s.size ∧
      cells (!d) A B=pre++visited++tail ∧
      (∀q∈visited,e.r.1≤q.point.1 ∧ ∃z∈xs,q.point.1<z.point.1) ∧
      Patch s.heap t.heap (xs.map Cell.addr) ∧ t.heap.keys=s.heap.keys ∧
      (∀q∈xs,read t.heap q.addr 5=some (ptr ((Partners.partner q.point (cells (!d) A B)).map Cell.addr))) ∧
      ∀i : Reg,i.val<120 → t.reg i=s.reg i := by
  obtain ⟨pre,ys,split⟩ := List.append_of_mem source
  let ok := input.ready
  have increasing := ok.order (!d)
  rw [split] at increasing
  obtain ⟨_,suffix,preFirst⟩ := List.pairwise_append.mp increasing
  have miss (q : Cell) (m : q∈xs) (z : Cell) (n : z∈pre) (eq : z.point=q.point) : False := by
    have exists_ : z.point∈UpperChain S := (ok.side_points (!d)).trans (ok.legal.side_canonical (!d)) ▸
      List.mem_map_of_mem (f:=Cell.point) (split ▸ List.mem_append_left _ n)
    have fresh_ : q.point∈v.fresh := fresh ▸ List.mem_map_of_mem m
    have vertex : q.point∈upperVertices S := eq ▸ mem_upperChain.mp exists_
    have past := shared_past archive faces indexed edit left right cuts legal.shrinking false lost_ fresh_ vertex
    have before := preFirst z n prop.b List.mem_cons_self
    exact before.not_ge (inc.right ▸ eq ▸ past)
  obtain ⟨_,_,opposite,_⟩ := Discovery.inputs (m:=Narrow (beforeCall s (locate es p) dir)) ok d input.ext
  have all_ : Chain s.heap 1 (prop.b::ys) := chain_suffix pre _ (split ▸ opposite)
  let u := ((s.put 121 (.ptr prop.b.addr)).put 120 (s.reg 29)).put 122 .nil
  have load_ := read_exec (s:=s) (d:=121) saved row.b
  have exec : startSaved.exec s=some u := by simp only [startSaved,Script.exec,load_,Option.bind_some];rfl
  have packet : s.reg 29=head xs := input.head
  obtain ⟨t,visited,tail,run,shape,ends_,patch,keys,marks,frame⟩ := scan_from u xs pre (prop.b::ys)
    (by simpa [u,Store.put,Function.update] using packet) (by simp [u,Store.put,Function.update];rfl) rfl
    input.chain all_ (Discovery.increasing ok.legal legal gone) suffix miss
  have source_ : cells (!d) A B=pre++visited++tail := by rw [split,shape,List.append_assoc]
  refine ⟨t,pre,visited,tail,(Routine.seq_runs 5 ((startSaved.sound 5 exec).1) run).mono le_rfl (by change max s.size s.size≤s.size;simp),source_,?_,patch,keys,?_,?_⟩
  · intro q m;refine ⟨?_,ends_ q m⟩
    have here : q∈prop.b::ys := shape ▸ List.mem_append_left _ m
    rcases List.mem_cons.mp here with rfl|later
    · exact (congrArg Prod.fst inc.right).symm.le
    · exact inc.right ▸ ((List.pairwise_cons.mp suffix).1 _ later).le
  · intro q m;simpa only [split] using marks q m
  · intro i little
    have off (r : Reg) (big : 120≤r.val) : i≠r := fun eq => (lt_of_lt_of_le little big).ne (congrArg Fin.val eq)
    rw [frame i little];simp [u,Store.put,off 120 (by decide),off 121 (by decide),off 122 (by decide)]

theorem saved_source_runs (s : Mem)
    (input : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir lh rh A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) (away : p∉I.side (!d))
    {table : CandidateTable S} {a b : End} (archive : Sites table a b)
    (faces : E→Option (Point × Point)) (indexed : ∀e,Facing e (faces e))
    {v : SpliceView} (edit : v.Valid V T) (fresh : v.fresh=xs.map Cell.point) {l r}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V))
    {e : E} (lost_ : (⟨v.old,false,e⟩ : Entry _)∈LostEquality.rows faces archive)
    (prop : Proposal) (inc : IncidentEdges e prop) (source : prop.b∈cells (!d) A B)
    (row : prop.Stored s.heap) (saved : s.reg 50=.ptr prop.row) (privacy : ∀q∈xs,q.base∉[dir,lh,rh])
    {z : ℕ} (pivot : s.reg 0=.ptr z) (back : read base.heap z 2=some (.ptr (locate es p)))
    (parent : read base.heap (locate es p) 8=some (.ptr dir)) :
    let other := oldAt I es (cells (!d) A B)
    ∃ t pre visited tail marked reg joined retired prefix_ old suffix ids,
      (savedSource d).Runs s t (startSaved.cost+1+(16*xs.length+6*visited.length+1)+1+sourceTime xs.length)
        (s.size+newCount other xs) ∧ cells (!d) A B=pre++visited++tail ∧
      (∀q∈visited,e.r.1≤q.point.1 ∧ ∃z∈xs,q.point.1<z.point.1) ∧
      t.heap=joined.heap ∧ Extends retired.heap t.heap ∧ t.reg 0=.ptr (locate es p) ∧ Ports s t lh rh ∧ old.point=p ∧
      Patch s.heap marked.heap (xs.map Cell.addr) ∧
      ∃ st : Transition d base marked reg joined retired I dir lh rh A B es prefix_ old suffix xs ids pkt,
        Staged ⟨retired.regs,t.heap⟩ st.model.next dir lh rh st.model.A' st.model.B' st.model.loc I.visible := by
  obtain ⟨u,pre,visited,tail,first,split,bounds,patch,keys,marks,frame⟩ :=
    mark_saved s input legal gone archive faces indexed edit fresh left right cuts lost_ prop inc source row saved
  have preserved (i : Reg) (member : i∈callerPorts) : u.reg i=s.reg i := by
    apply frame
    simp only [callerPorts,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,marked,reg,joined,retired,P,z,Q,ids,run,hs⟩ :=
    shared_from s input legal gone away privacy pivot back parent first patch keys marks preserved
  exact ⟨t,pre,visited,tail,marked,reg,joined,retired,P,z,Q,ids,run,split,bounds,hs⟩

end DCH.Merger.Physical.PaperReplace.GuardPartners
