module

public import DCH.Merger.Machine.ScanPivotNativeDuoInner
import Mathlib.Tactic

/-! Execute the capped search with charged skips and preserve the public heap frame plus the mate table. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def edit (d : Bool) : Routine 10 9 := .seq 0 (Memo.retire.code 0) (replace (Trim.rebuild d) d)

theorem actual (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Trim.Receipt I d p L skipped) (gone : p∉L) :
    ∃t es loc,(edit d).Runs s t (1160+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ (spliced f p L) ∧ Table t.heap target_ loc (spliced f p L) := by
  obtain ⟨reg,es,ready,agree⟩ := initial.1.expose
  obtain ⟨_,_,_,_,_,_,view,cut,inside,rfl⟩ := pass.resolve_left (fun h => gone h.1)
  obtain ⟨b,go,a,h,r9,writes,table⟩ := retire_exec law tab
    (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) arg
  have house := writes.stored initial
  obtain ⟨g,es',old,align_⟩ := house.1.expose
  obtain ⟨t,loc,run,result,output,new_,fields⟩ := inner house law table old rfl align_ (a.trans arg)
    (r9.trans root) (by rw [h];exact writes.packet packet) legal gone away dis private_ cut view inside
  have size : b.size=s.size := congrArg Finset.card writes.size
  rw [size] at run
  have fee : Memo.retire.cost≤19 := by decide +kernel
  have transfer {i : ℕ} (ne : i∉owned dir l r A B es) :=
    private_rows ready agree old align_ ne
  refine ⟨t,es,loc,(Routine.seq_runs 0 (Memo.retire.sound 0 go).1 run).mono (by omega) (by omega),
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


def dispatch (d : Bool) : Routine 10 9 :=
  .seq 0 (Init.compareHead.code 0) <|
    .branch (.equal 6 7) ((assign (.clear 0)).code 0) (edit d)

def algorithm (d : Bool) : Routine 10 9 :=
  .seq 0 ((assign (.clear 3)).code 0) (.branch (.equal 3 1) (edit d) (dispatch d))

def bookAfter (f : Mate) (p : Point) (L : List Point) := if p∈L then f else spliced f p L

theorem local_call (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass_ : Trim.Receipt I d p L skipped) :
    ∃t es loc,(algorithm d).Runs s t (1177+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ (bookAfter f p L) ∧ Table t.heap target_ loc (bookAfter f p L) := by
  let budget := 1160+357*L.length+371*(fresh_).length+320*skipped.length
  let b := s.put 3 .nil
  have first : ((assign (.clear 3)).code 0).Runs s b 1 s.size :=
    ((assign (.clear 3)).sound 0 (s:=s) (t:=b) rfl).1
  have size : b.size=s.size := rfl
  have empty : s.reg 1=.nil ↔ L=[] := by
    obtain ⟨ys,hi,_,pt,_⟩ := packet.contents
    cases ys <;> simp [hi,←pt,head]
  have pass {u t : Local} {es loc} (heap : u.heap=s.heap) (out : Compact.Result D u t dir l r A B es I d p L start loc ∧ OutputOwned u t dir l r A B es ∧ Law target_ (bookAfter f p L) ∧ Table t.heap target_ loc (bookAfter f p L)) :
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧ Law target_ (bookAfter f p L) ∧ Table t.heap target_ loc (bookAfter f p L) := by
    obtain ⟨out,frame,next⟩ := out
    refine ⟨?_,?_,next⟩
    · have sz : u.size=s.size := by simp [Store.size,heap]
      exact ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←heap];exact out.resident,by rw [←heap];exact out.frame⟩
    · simpa [OutputOwned,heap] using frame
  by_cases ne : L=[]
  · have test : (Comparison.equal 3 1).target b=some true := by
      simp [b,Store.put,Comparison.target,Function.update,empty.mpr ne]
    obtain ⟨t,es,loc,run,at_,result⟩ :=
      actual (s:=b) initial law tab arg root packet legal away dis private_ pass_ (by simp [ne])
    have pick := Routine.branch_runs (P:=edit d) (Q:=dispatch d) test run
    exact ⟨t,es,loc,(Routine.seq_runs 0 first pick).mono (by omega) (by omega),at_,pass (u:=b) rfl (by simpa [bookAfter,ne] using result)⟩
  have test : (Comparison.equal 3 1).target b=some false := by
    simp [b,Store.put,Comparison.target,Function.update,Ne.symm (mt empty.mp ne)]
  obtain ⟨u,exec,eq,entry,pkt,dir_,check⟩ := Init.compareHead_exec (s:=b) initial arg packet legal
  have heap : u.heap=s.heap := eq
  have sz : u.size=s.size := by simp [Store.size,heap]
  have go := (Init.compareHead.sound 0 exec).1
  have paid : Init.compareHead.cost≤12 := by decide
  have done_ {t : Local} {k} (run : (dispatch d).Runs b t k (s.size+2*L.length+(fresh_).length))
      (cost : k≤budget+14) :
      (algorithm d).Runs s t (1177+357*L.length+371*(fresh_).length+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) := by
    have act := Routine.branch_runs (P:=edit d) (Q:=dispatch d) test run
    exact (Routine.seq_runs 0 first act).mono (by omega) (by omega)
  by_cases keep : p∈L
  · rw [decide_eq_true keep] at check
    obtain ⟨reg,es,ready,_⟩ := initial.1.expose
    have tiny : ((assign (.clear 0)).code 0).Runs u (u.put 0 .nil) 1 u.size :=
      ((assign (.clear 0)).sound 0 (s:=u) (t:=u.put 0 .nil) rfl).1
    have branch_ := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=edit d) check tiny
    have one := Solo.retain_one initial.1.index.choose_spec.legal legal keep
    have id_ (xs : List Point) : splice p [p] xs=xs := by
      induction xs with
      | nil => rfl
      | cons z zs ih => by_cases m : z=p <;> simp [splice,m,ih]
    have id : target_=I := by cases d <;> simp [Inputs.replace,one,id_,Inputs.write,Inputs.side]
    have same : bookAfter f p L=f := ite_eq_left keep
    refine ⟨_,es,start,done_ ((Routine.seq_runs 0 go branch_).mono le_rfl (by omega)) (by omega),
      ⟨reg,ready⟩,pass heap ⟨Init.unchanged (heap ▸ initial) legal keep,?_,by rw [id,same];exact law,by rw [id,same];exact (heap ▸ tab : Table u.heap I start f)⟩⟩
    intro xs hd
    cases xs with
    | nil => simp
    | cons c cs => exact False.elim (Word.noConfusion (show Word.nil=.ptr c.addr from hd))
  · rw [decide_eq_false keep] at check
    have pkt' : u.reg 1=s.reg 1 := pkt
    obtain ⟨t,es,loc,run,at_,out⟩ :=
      actual (s:=u) (heap ▸ initial) law (heap ▸ tab) (entry.trans arg) (dir_.trans root)
        (by rw [pkt',heap];exact packet) legal away dis private_ pass_ keep
    have branch_ := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=edit d) check run
    exact ⟨_,es,loc,done_ ((Routine.seq_runs 0 go branch_).mono le_rfl (by omega)) (by omega),
      heap ▸ at_,pass heap (by simpa [bookAfter,keep] using out)⟩


end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
