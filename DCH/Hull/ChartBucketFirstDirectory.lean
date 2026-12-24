module

public import DCH.Hull.ChartBucketFirstKeys
import Mathlib.Tactic

/-! Run the endpoint pass of a one-report publication on an empty tree.
The two leaves and parent are allocated and registered on the same
heap, with the historical sidecar returned alongside the query root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report Leaf)
open Sentinels.Symbolic.RecordKeys (Row Key)
open BucketMemory.Native.Historical (Preserves SideAt)
open PairPage (Seat Bare Child Mem Code Program)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {c : Config} {epoch : Epoch} {r : Report} {q : Rows 6} {fb : Row} {m : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ} {i j : ℕ}

def save : PairPage.Code := ops [.assignment (.copy 0 14),.assignment (.copy 15 1)]
def sort : PairPage.Code := ops [.assignment (.copy 0 1),.assignment (.copy 14 0)]
def single := LeafPage.program.bank 33
def program : PairPage.Program := .seq 0 single (.seq 0 (save.code 0)
  (.seq 0 single (.seq 0 (sort.code 0) PairPage.install)))

def lowRegs (s : Mem) := s.base (R:=14) (K:=33)
def returned (s : Mem) (t : Registry.Native.Mem) := t.extend (s.extra (R:=14) (K:=33))

theorem single_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (unused : ¬c.active epoch.tree.fresh) (x : Leaf) (ptr : s.reg 1=.ptr i)
    (arg : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃t post b q',single.Runs s (returned s t) 147 (s.size+11) ∧
      LeafDone c epoch x q fb (lowRegs s) t m post b q' ∧
      (returned s t).reg 0=t.reg 0 ∧ (returned s t).reg 14=s.reg 14 ∧ (returned s t).reg 15=s.reg 15 := by
  obtain ⟨t,post,b,q',run,done⟩ := LeafPage.prepare_leaf_runs (lowRegs s) old unused x ptr arg
  have lifted := LeafPage.program.bank_runs (s.extra (R:=14) (K:=33)) run
  unfold lowRegs at lifted
  rw [Store.extend_base] at lifted
  refine ⟨_,_,_,_,lifted,done,?_,?_,?_⟩
  · change (returned s t).reg (Fin.castAdd 33 0)=_
    simp only [returned,Store.extend,Fin.addCases_left]
  · change (returned s t).reg (Fin.natAdd 14 0)=_
    simp only [returned,Store.extend,Fin.addCases_right];rfl
  · change (returned s t).reg (Fin.natAdd 14 1)=_
    simp only [returned,Store.extend,Fin.addCases_right];rfl

structure Done (c : Config) (epoch : Epoch) (r : Report) (q : Rows 6) (fb : Row)
    (s t : Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) : Prop where
  root : t.reg 0=post.root
  current : Archive post t.heap b (Stream.inserted post epoch [r]) q' fb
  stable : Stream.Stable post t.heap b (Stream.inserted post epoch [r]) fb (t.reg 1)
  next : Continuation c post q q' fb
  previous : Preserves s.heap t.heap
  origin : PairPage.Origin post t.heap q fb (target epoch r).root
  reserved : ∀j,post.active j → j<(target epoch r).fresh
  space : post.space t.heap b≤c.space s.heap m+92
  paid : 41425+post.potential b (Stream.inserted post epoch [r])≤c.potential m epoch+41425

theorem program_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r]) (lo : s.reg 1=.ptr i) (hi : s.reg 15=.ptr j)
    (lower : SideAt fb c.tag q i (.key (Key.named c.tag r.lo)))
    (upper : SideAt fb c.tag q j (.key (Key.named c.tag r.hi))) :
    ∃t post b q',program.Runs s t 41425 (s.size+86) ∧ Done c epoch r q fb s t m post b q' := by
  have dormant (u) : ¬c.active u := fun hit => by
    have mem := old.index.joint.allocated _ hit
    simp [blank] at mem
  have vacant : Bare c s.heap m := by intro z hz;simp [blank] at hz
  obtain ⟨a,d,f,q₁,make,one,ptr,_,carry⟩ := single_runs s old (dormant _) r.lo lo lower
  let v := returned s a
  let w := (v.put 14 (v.reg 0)).put 1 (v.reg 15)
  have move : save.exec v=some w := by simp [save,w,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have wrep : Archive d w.heap f (start epoch r) q₁ fb := reserve_ok one.archive
  have empty_ (u) (ne : u≠epoch.tree.fresh) : ¬d.active u :=
    fun h => ((one.active _).mp h).elim ne (dormant _)
  have fresh : ¬d.active (start epoch r).tree.fresh := empty_ _ (show epoch.tree.fresh+2≠epoch.tree.fresh by omega)
  have input : SideAt fb d.tag q₁ j (.key (Key.named d.tag r.hi)) := by
    rw [one.tag];exact upper.mono one.reads
  obtain ⟨b,g,n,q₂,second,two,right,prev,_⟩ := single_runs w wrep fresh r.hi (carry.trans hi) input
  let p := returned w b
  let z := (p.put 1 (p.reg 0)).put 0 (p.reg 14)
  have order : sort.exec p=some z := by simp [sort,z,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have earlier : Bare d w.heap f := bare one old vacant
  have now : Bare g z.heap n := bare two wrep earlier
  obtain ⟨l,leftSeat⟩ := seat one
  obtain ⟨k,rightSeat⟩ := seat two
  have left : Seat g z.heap fb (low epoch r) l := keep_seat two leftSeat
  have later : Seat g z.heap fb (high epoch r) k := rightSeat
  have aSite : d.root=.ptr (d.page epoch.tree.fresh) := one.nonempty.choose_spec.1
  have lo' : z.reg 0=.ptr (g.page (low epoch r).1) := by
    rw [show g.page (low epoch r).1=d.page epoch.tree.fresh from two.address _ leftSeat.live]
    exact prev.trans (ptr.trans (one.root.trans aSite))
  have hi' : z.reg 1=.ptr (g.page (high epoch r).1) :=
    right.trans (two.root.trans two.nonempty.choose_spec.1)
  have unallocated : ¬g.active (parent epoch) := by
    intro hit
    rcases (two.active _).mp hit with eq|mem
    · change epoch.tree.fresh+1=epoch.tree.fresh+2 at eq;omega
    · exact empty_ _ (show epoch.tree.fresh+1≠epoch.tree.fresh by omega) mem
  have head : (target epoch r).extents (parent epoch)=Sentinels.Symbolic.self 1
      (Sentinels.Symbolic.pair (parent epoch) (low epoch r) (high epoch r)) := Function.update_self ..
  have same (u) (hu : g.active u) : (target epoch r).extents u=(staged epoch r).tree.extents u :=
    Function.update_of_ne (fun (eq : u=parent epoch) => unallocated (eq ▸ hu)) ..
  obtain ⟨t,post,fleet,q',install,fin⟩ := PairPage.install_runs z
    (show Archive g z.heap n (staged epoch r) q₂ fb from two.archive) now left later
    (by simp [low,high]) lo' hi' unallocated (target epoch r) rfl head same
  have full := Routine.seq_runs 0 make (Routine.seq_runs 0 (save.sound 0 move).1
    (Routine.seq_runs 0 second (Routine.seq_runs 0 (sort.sound 0 order).1 install)))
  have cont := ((continuation one).trans (continuation two)).trans fin.continuation
  have eq := inserted_eq empty (cont.logical _ _ _ _ logical)
  have sz : v.size≤s.size+11 := make.output_size
  have sw : w.size=v.size := rfl
  have sp : p.size≤w.size+11 := second.output_size
  have sz' : z.size=p.size := rfl
  refine ⟨t,post,fleet,q',full.mono (by decide) ?_,fin.root,?_,?_,cont,
    fun j row rd => fin.previous _ _ (two.before _ _ (one.before j row rd)),?_,?_,?_,?_⟩
  · change max (s.size+11) (max v.size (max (w.size+11) (max p.size (z.size+64))))≤_
    omega
  · rw [eq];exact fin.current
  · rw [eq];exact fin.stable
  · obtain ⟨c',h,g',x,y,l',b',u,r',d',a',cs,ord,nav,v',D,db,root,dist,unused,sx,sy,keep,rest⟩ := fin.origin
    exact ⟨c',h,g',x,y,l',b',u,r',d',a',cs,ord,nav,v',D,db,root,dist,unused,sx,sy,
      fun j row rd => keep _ _ (two.reads _ _ (one.reads j row rd)),rest⟩
  · intro j hj
    change j<epoch.tree.fresh+3
    rcases (fin.active _).mp hj with eq|before
    · unfold parent at eq;omega
    rcases (two.active _).mp before with eq|before
    · change j=epoch.tree.fresh+2 at eq;omega
    rcases (one.active _).mp before with eq|before
    · omega
    exact (dormant _ before).elim
  · have c1 : d.space a.heap f≤c.space s.heap m+13 := one.space
    have c2 : g.space b.heap n≤d.space a.heap f+13 := two.space
    have c3 : post.space t.heap fleet≤g.space b.heap n+66 := fin.space
    omega
  · rw [eq]
    have cost1 : 147+d.potential f epoch≤c.potential m epoch+147 := one.cost
    have cost2 : 147+g.potential n epoch≤d.potential f epoch+147 := two.cost
    have cost3 : 41119+post.potential fleet epoch≤g.potential n epoch+41119 := fin.paid
    change 41425+post.potential fleet epoch≤_
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.First
