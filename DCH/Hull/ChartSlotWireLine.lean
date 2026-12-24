module

public import DCH.Hull.ChartSlotWireFootprint
import Mathlib.Tactic

/-! Each chosen input advances past its matching vertex. Strict order excludes every remaining parent point from the discarded prefix of that child. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

variable {a : Sources}
def Ordered (X : List Vertex) := X.Pairwise (fun u v => u.point.1<v.point.1)
def Aligned (H : Rows 9) (a : Sources) (Y : List Vertex) :=
  ∀y∈Y,∃d,sideTag H y d ∧ ∃x∈a d,x.point=y.point ∧ x.base=y.base

def cost (a : Sources) (Y : List Vertex) :=
  30*Y.length+9*((a false).length+(a true).length)+1

theorem rebate (split_ : a side=L++x::R) :
    9*L.length+28+cost (Function.update a side R) Y+2 ≤ cost a (y::Y) := by
  cases side <;> simp only [cost,List.length_cons,Function.update_self,split_,
    List.length_append,Function.update_of_ne (by decide : true≠false),
    Function.update_of_ne (by decide : false≠true)] <;> omega

theorem Ordered.tail (h : Ordered (L++x::R)) : Ordered R :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).2

theorem Ordered.later {z : Vertex} (h : Ordered (L++x::R)) (mem : z∈L++x::R)
    (lt : x.point.1<z.point.1) : z∈R := by
  rcases List.mem_append.mp mem with inL|inR
  · exact False.elim ((List.pairwise_append.mp h).2.2 _ inL _ List.mem_cons_self |>.not_ge lt.le)
  · rcases List.mem_cons.mp inR with rfl|yes
    · exact lt.false.elim
    · exact yes

theorem Aligned.later (old : Aligned H a (y::Y)) (ordered : Ordered (y::Y))
    (src : Ordered (a side)) (split_ : a side=L++x::R) (pt : x.point=y.point)
    (edit : Scanned H K [y]) : Aligned K (Function.update a side R) Y := by
  intro v hv
  obtain ⟨d,tag,z,hz,p,b⟩ := old v (.tail y hv)
  refine ⟨d,edit.tag tag,z,?_,p,b⟩
  by_cases e : d=side
  · subst d;rw [Function.update_self]
    rw [split_] at src hz
    exact src.later hz (by rw [pt,p];exact (List.pairwise_cons.mp ordered).1 _ hv)
  · rw [Function.update_of_ne e];exact hz

structure Ready (s : Machine) (a : Sources) (Y : List Vertex) : Prop where
  on_ : Begun s Y
  both : ∀d,s.reg (cursorReg d)=cursor (a d)
  paths : ∀d,Path s.heap (a d)
  sorted : ∀d,Ordered (a d)
  output : Path s.heap Y
  order : Ordered Y
  aligned : Aligned s.heap a Y

theorem Ready.more (old : Ready s a (y::Y))
    (res : Bound s t side y x Y R)
    (split_ : a side=L++x::R) (pt : x.point=y.point)
    (edit : Scanned s.heap t.heap [y]) :
    Ready t (Function.update a side R) Y := by
  have enough : Ordered (a side) := old.sorted side
  refine ⟨res.next,?_,?_,?_,edit.path old.output.tail,(List.pairwise_cons.mp old.order).2,
    old.aligned.later old.order enough split_ pt edit⟩
  · intro b
    by_cases eq : b=side
    · subst b;rw [Function.update_self];exact res.src
    · have other : b=(!side) := by cases b <;> cases side <;> simp_all
      rw [Function.update_of_ne eq,other,res.peer];exact old.both _
  · intro b
    by_cases eq : b=side
    · subst b;rw [Function.update_self]
      have full := old.paths side
      rw [split_] at full
      exact edit.path (Merger.Physical.Chain.tail (tailPath full))
    · rw [Function.update_of_ne eq];exact edit.path (old.paths b)
  · intro b
    by_cases eq : b=side
    · subst b;rw [Function.update_self]
      rw [split_] at enough;exact enough.tail
    · rw [Function.update_of_ne eq];exact old.sorted b

theorem Matched.before {src : Sources} (h : Matched H (Function.update src side R) y)
    (split_ : src side=L++x::R) : Matched H src y := by
  obtain ⟨b,tag,z,hz,pt,read_⟩ := h
  refine ⟨b,tag,z,?_,pt,read_⟩
  by_cases eq : b=side
  · subst b;rw [Function.update_self] at hz
    rw [split_];exact List.mem_append_right _ (.tail _ hz)
  · rw [Function.update_of_ne eq] at hz;exact hz

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
