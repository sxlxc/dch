module

public import DCH.Merger.Machine.ScanPivotNativeMemoEdit
import Mathlib.Tactic

/-! Public receipt with the before and after cache. The ordinary sibling-length bound still holds on every call, including mixed-side histories. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f F : Mate}

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f F : Mate)
    (skipped : List Point) :=
  (p∈L ∧ F=f ∧ skipped=[]) ∨
    (p∉L ∧ ∃U V left right,Tie.Cut I d p L U V ∧ I.visible=left++p::right ∧
      Survey (I.replace d p L) d U L V left (I.report (I.replace d p L)) right (spliced f p L) F skipped)

theorem receipt (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃F skipped,Receipt I d p L f F skipped := by
  by_cases keep : p∈L
  · exact ⟨_,[],.inl ⟨keep,rfl,rfl⟩⟩
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have missing := absent ready legal keep away
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice missing legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  obtain ⟨U,V,piece⟩ := Tie.split ready.legal legal keep
  obtain ⟨F,skip,path⟩ := survey (law.after ready.legal legal keep missing dis) ready.legal legal dis piece cut now
  exact ⟨_,_,.inr ⟨keep,U,V,left,right,piece,cut,path⟩⟩

theorem Receipt.bound (path : Receipt I d p L f F skipped) :
    skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀q∈skipped,q∉fresh_ := by
  rcases path with ⟨_,_,rfl⟩|⟨_,U,V,left,right,_,_,walk⟩
  · simp
  · have eq : (target_).side (!d)=I.side (!d) := by cases d <;>rfl
    exact ⟨walk.bound.1,eq ▸ walk.bound.2.1,fun _ h v => walk.bound.2.2 h v⟩

theorem Receipt.limit (path : Receipt I d p L f F skipped) :
    skipped.length≤(I.side (!d)).length :=
  List.Nodup.length_le_of_subset path.bound.1 path.bound.2.1

def edit (d : Bool) : Routine 10 9 := .seq 0 (retire.code 0) (replace (rebuild d) d)

theorem actual (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L f F skipped) (gone : p∉L) :
    ∃t es loc,(edit d).Runs s t (1700+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,agree⟩ := initial.1.expose
  obtain ⟨_,_,_,_,_,view,cut,plan⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨b,go,a,h,r9,writes,table⟩ := retire_exec law tab
    (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) arg
  have house := writes.stored initial
  obtain ⟨g,es',old,align_⟩ := house.1.expose
  obtain ⟨t,loc,run,result,output,new_,fields⟩ := inner house law table old rfl align_ (a.trans arg)
    (r9.trans root) (by rw [h];exact writes.packet packet) legal gone away dis private_ cut view plan
  have size : b.size=s.size := congrArg Finset.card writes.size
  rw [size] at run
  have fee : retire.cost≤19 := by decide +kernel
  have transfer {i : ℕ} (ne : i∉owned dir l r A B es) :=
    private_rows ready agree old align_ ne
  refine ⟨t,es,loc,(Routine.seq_runs 0 (retire.sound 0 go).1 run).mono (by omega) (by omega),
    ⟨reg,ready⟩,⟨size ▸ result.size,result.stable,result.valid,result.output,?_,?_⟩,?_,new_,fields⟩
  · obtain ⟨C,E,after,pkt,change⟩ := result.resident
    refine ⟨C,E,after,pkt,?_⟩
    unfold PrivateChange at change ⊢
    rw [writes.size] at change
    exact change
  · intro i hi ne
    exact (result.frame _ (writes.size ▸ hi) (transfer ne)).trans (writes.before ready agree ne)
  · intro cells hd ch i hi
    simpa [writes.size] using (output cells hd ch i hi).imp_right (not_imp_not.mp transfer)

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
