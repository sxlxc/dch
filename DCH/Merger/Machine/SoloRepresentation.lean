module

public import DCH.Merger.Machine.SoloMachine
public import DCH.Merger.Machine.SourceOwnership
import Mathlib.Tactic

/-! Point-indexed public locators and ownership for a physical source
with no opposite occurrences. Lookup functions below describe the
representation and do not appear in the pointer-machine bytecode. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloMachine
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def searchBase (xs : List Cell) (p : Point) := ((xs.find? (fun q => decide (q.point=p))).map Cell.base).getD 0

theorem searchBase_mem {xs : List Cell} (nd : (xs.map Cell.point).Nodup) {q : Cell} (mem : q∈xs) :
    searchBase xs q.point=q.base := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [searchBase]
    · have ne : x.point≠q.point := fun e => absent (e ▸ List.mem_map_of_mem (f:=Cell.point) mem)
      simpa [searchBase,List.find?,ne] using ih nd mem

def locations (s : program.machine.State) (xs : List Cell) : LocatorTable :=
  ⟨SourceRows.address xs,program.read s⟩

def baseTable (xs : List Cell) : Bases := fun _ => searchBase xs

structure Rep (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bases : Bases) : Prop where
  legal : I.Legal
  data : ∃ (d : Bool) (xs : List Cell) (root : ℕ), I.side (!d)=[] ∧ xs.map Cell.point=I.side d ∧
    Thread s.heap root xs ∧ s.reg 9=.ptr root ∧ s.heap.keys.card≤2*xs.length+1 ∧
    (∀ q∈xs, loc.locate q.point=q.addr ∧ bases d q.point=q.base) ∧ loc.deref=program.read s

theorem canonical_rep {s I d xs root} (legal : I.Legal) (other : I.side (!d)=[]) (points : xs.map Cell.point=I.side d)
    (src : Thread s.heap root xs) (hdr : s.reg 9=.ptr root) (size : s.heap.keys.card≤2*xs.length+1) :
    Rep s I (locations s xs) (baseTable xs) := by
  have nd : (xs.map Cell.point).Nodup := by
    rw [points]; exact (BaseChain.of_canonical (legal.side_canonical d)).increasing.imp (fun lt e => lt.ne (congrArg Prod.fst e))
  exact ⟨legal,d,xs,root,other,points,src,hdr,size,fun q h => ⟨SourceRows.address_eq nd h,searchBase_mem nd h⟩,rfl⟩

theorem decoded_base {s : program.machine.State} {q : Cell} (payload : HasPayload s.heap q) :
    program.baseOf s q.addr=some q.base ∧ program.pointAt s q.base=some q.point := by
  obtain ⟨row,lk,p⟩ := fetch payload.1
  obtain ⟨base,lb,x,y⟩ := payload.2
  exact ⟨by simp [Program.baseOf,show program.field 0=(0 : Fin 9) from rfl,lk,p],
    by simp [Program.pointAt,show program.field 0=(0 : Fin 9) from rfl,show program.field 1=(1 : Fin 9) from rfl,lb,x,y]⟩

theorem side_eq {I : Inputs} {a b : Bool} (other : I.side (!a)=[]) {p : Point} (mem : p∈I.side b) : b=a := by
  cases a <;> cases b <;> first | rfl | simp_all

theorem Rep.stored {s I loc bases} (rep : Rep s I loc bases) {d p} (mem : p∈I.side d) :
    program.pointAt s (bases d p)=some p := by
  obtain ⟨a,xs,root,empty,points,source,_,_,table,_⟩ := rep.data
  obtain rfl := side_eq empty mem
  obtain ⟨q,member,rfl⟩ := List.mem_map.mp (points ▸ mem)
  rw [(table q member).2]; exact (decoded_base (Chain.hasPayload source.cells member)).2

theorem Rep.deref {s I loc bases} (rep : Rep s I loc bases) {p} (mem : p∈I.visible) :
    ∃ a, bases.owns I p a ∧ program.baseOf s (loc.locate p)=some a := by
  obtain ⟨d,xs,root,empty,points,source,_,_,table,_⟩ := rep.data
  rw [Solo.visible d rep.legal empty] at mem
  obtain ⟨q,member,rfl⟩ := List.mem_map.mp (points ▸ mem)
  have t := table q member
  exact ⟨q.base,⟨d,mem,t.2⟩,t.1 ▸ (decoded_base (Chain.hasPayload source.cells member)).1⟩

theorem Rep.valid {s I loc bases} (rep : Rep s I loc bases) : loc.Valid I := by
  intro p hp
  obtain ⟨a,⟨d,hd,e⟩,base⟩ := rep.deref hp
  obtain ⟨_,_,_,_,_,_,_,_,_,view⟩ := rep.data
  rw [view,Program.read,base]
  simpa [←e] using rep.stored hd

theorem Rep.live {s I loc bases} (rep : Rep s I loc bases) : s.heap.keys.card≤2*(1+I.left.length+I.right.length) := by
  obtain ⟨d,xs,_,_,points,_,_,size,_,_⟩ := rep.data
  have len : xs.length=(I.side d).length := by simpa using congrArg List.length points
  cases d <;> simp [Inputs.side] at len <;> omega

theorem install_points (q : Cell) (xs : List Cell) : (SoloReplace.install q xs).map Cell.point=xs.map Cell.point := by
  cases xs with
  | nil => rfl
  | cons x rest => by_cases eq : x.point=q.point <;> simp [SoloReplace.install,Rebase.withBase,eq]

theorem install_bases (q : Cell) (xs : List Cell) :
    (SoloReplace.install q xs).map (fun x => (x.point,x.base))=xs.map (fun x => (x.point,x.base)) := by
  cases xs with
  | nil => rfl
  | cons x rest => by_cases eq : x.point=q.point <;> simp [SoloReplace.install,Rebase.withBase,eq]

end DCH.Merger.Physical.SoloMachine
