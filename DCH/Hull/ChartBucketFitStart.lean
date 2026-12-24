module

public import DCH.Hull.ChartBucketFitPair
public import DCH.Hull.ChartBucketFitHead
import Mathlib.Tactic

/-! The first two registered leaves expose the preserved edit
footprint of the original payload. These witnesses are passed through
the paired-root install in the very same first-report program. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}
variable {xx yy : Child} {lo_ hi_ p : ℕ} {rep : Sentinels.Symbolic.Report} {ids : List ℕ} {ticket : Point→ℕ}

theorem first_masked {rs} {A : Finset ℕ} (s : PairPage.Mem) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket (rep::rs)) (lo : s.reg 1=.ptr i) (hi : s.reg 15=.ptr j)
    (lower : SideAt fb c.tag source i (.key (Key.named c.tag rep.lo)))
    (upper : SideAt fb c.tag source j (.key (Key.named c.tag rep.hi)))
    (keyRead : Preserves source q) (live : A⊆q.keys) (clear : ∀i∈source.keys,i∉A) :
    ∃t post b a,First.program.Runs s t 41425 (s.size+86) ∧ t.reg 0=post.root ∧
      Ready post b (mask t.heap A) (Stream.inserted post epoch [rep]) fb source (initialRoot epoch rep) a (t.reg 1) ∧
      Continuation c post source source fb ∧ (∀j,post.active j → j<epoch.tree.fresh+3) ∧
      post.potential b (Stream.inserted post epoch [rep])≤c.potential m epoch ∧
      Preserves s.heap t.heap := by
  have dormant (u) : ¬c.active u := fun hit => by
    have mem := old.index.joint.allocated _ hit
    simp [blank] at mem
  have vacant : Bare c s.heap m := by intro z hz;simp [blank] at hz
  obtain ⟨a,d,f,q₁,make,one,ptr,_,carry⟩ := First.single_runs s old (dormant _) rep.lo lo (lower.mono keyRead)
  let v := First.returned s a
  let w := (v.put 14 (v.reg 0)).put 1 (v.reg 15)
  have move : First.save.exec v=some w := by simp [First.save,w,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have wrep : Archive d w.heap f (First.start epoch rep) q₁ fb := First.reserve_ok one.archive
  have empty_ (u) (ne : u≠epoch.tree.fresh) : ¬d.active u :=
    fun h => ((one.active _).mp h).elim ne (dormant _)
  have fresh : ¬d.active (First.start epoch rep).tree.fresh := empty_ _ (show epoch.tree.fresh+2≠epoch.tree.fresh by omega)
  have input : SideAt fb d.tag q₁ j (.key (Key.named d.tag rep.hi)) := by
    rw [one.tag];exact (upper.mono keyRead).mono one.reads
  obtain ⟨b,g,n,q₂,second,two,right,prev,_⟩ := First.single_runs w wrep fresh rep.hi (carry.trans hi) input
  let p := First.returned w b
  let z := (p.put 1 (p.reg 0)).put 0 (p.reg 14)
  have order : First.sort.exec p=some z := by simp [First.sort,z,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have earlier : Bare d w.heap f := First.bare one old vacant
  have now : Bare g z.heap n := First.bare two wrep earlier
  obtain ⟨l,leftSeat⟩ := Shield.leaf_seat old (dormant _) lo lower keyRead clear live make one
  have upper_ : SideAt fb d.tag source j (.key (Key.named d.tag rep.hi)) := by rw [one.tag];exact upper
  have saved : Preserves source q₁ := fun _ _ hit => one.reads _ _ (keyRead _ _ hit)
  have live₁ := live.trans (Payload.kept one.reads)
  obtain ⟨k,rightSeat⟩ := Shield.leaf_seat wrep fresh (carry.trans hi) upper_ saved clear live₁ second two
  have left : Seat g (mask z.heap A) fb (First.low epoch rep) l := Shield.kept_leaf (s:=w) two leftSeat
  have later : Seat g (mask z.heap A) fb (First.high epoch rep) k := rightSeat
  have aSite : d.root=.ptr (d.page epoch.tree.fresh) := one.nonempty.choose_spec.1
  have lo' : z.reg 0=.ptr (g.page (First.low epoch rep).1) := by
    rw [show g.page (First.low epoch rep).1=d.page epoch.tree.fresh from two.address _ leftSeat.live]
    exact prev.trans (ptr.trans (one.root.trans aSite))
  have hi' : z.reg 1=.ptr (g.page (First.high epoch rep).1) :=
    right.trans (two.root.trans two.nonempty.choose_spec.1)
  have unallocated : ¬g.active (First.parent epoch) := by
    intro hit
    rcases (two.active _).mp hit with eq|mem
    · change epoch.tree.fresh+1=epoch.tree.fresh+2 at eq;omega
    · exact empty_ _ (show epoch.tree.fresh+1≠epoch.tree.fresh by omega) mem
  have head : (First.target epoch rep).extents (First.parent epoch)=Sentinels.Symbolic.self 1
      (Sentinels.Symbolic.pair (First.parent epoch) (First.low epoch rep) (First.high epoch rep)) := Function.update_self ..
  have same (u) (hu : g.active u) : (First.target epoch rep).extents u=(First.staged epoch rep).tree.extents u :=
    Function.update_of_ne (fun (eq : u=First.parent epoch) => unallocated (eq ▸ hu)) ..

  have active (j) (hj : g.active j) : j=(First.low epoch rep).1 ∨ j=(First.high epoch rep).1 := by
    rcases (two.active _).mp hj with eq|old_
    · exact Or.inr eq
    rcases (one.active _).mp old_ with eq|old_
    · exact Or.inl eq
    · exact (dormant _ old_).elim
  have term : Coverage g (mask z.heap A) (First.staged epoch rep) fb (First.parent epoch) := by
    intro j hj _
    rcases active _ hj with eq|eq
    · subst j;exact ⟨_,_,rfl,left,(limits epoch rep).1⟩
    · subst j;exact ⟨_,_,rfl,later,(limits epoch rep).2⟩
  have keys_ : Catalog g source (First.staged epoch rep) fb :=
    fun i hi => (hi (blank_owner old blank i)).elim
  have cont := (First.continuation one).trans (First.continuation two)
  obtain ⟨t,post,fleet,a',install,root_,fin,next,new_,cost,keep⟩ := pair_masked (s:=z)
    (show Archive g z.heap n (First.staged epoch rep) q₂ fb from two.archive) now left later
    (by simp [First.low,First.high]) lo' hi' unallocated term (First.target epoch rep) rfl head same keys_
      (fun _ _ rd => cont.reads _ _ (keyRead _ _ rd)) (live₁.trans (Payload.kept two.reads)) clear
  have full := Routine.seq_runs 0 make (Routine.seq_runs 0 (First.save.sound 0 move).1
    (Routine.seq_runs 0 second (Routine.seq_runs 0 (First.sort.sound 0 order).1 install)))
  have reopen_ : reopen g (First.start epoch rep).tree.fresh=g := by
    unfold reopen
    rw [←two.nonempty.choose_spec.1]
  have preserve : Continuation c g source source fb := reopen_ ▸
    (resume (root:=(First.start epoch rep).tree.fresh) (h:=source) cont (fun _ _ rd => rd))
  have after := preserve.trans next
  have eq := First.head_eq empty (after.logical _ _ _ _ logical)
  have sz : v.size≤s.size+11 := make.output_size
  have sw : w.size=v.size := rfl
  have sp : p.size≤w.size+11 := second.output_size
  have sz' : z.size=p.size := rfl
  refine ⟨t,post,fleet,a',full.mono (by decide) ?_,root_,?_,after,?_,?_,fun _ _ rd =>
      keep _ _ (two.before _ _ (one.before _ _ rd))⟩
  · change max (s.size+11) (max v.size (max (w.size+11) (max p.size (z.size+64))))≤_
    omega
  · rw [eq];exact fin
  · intro j hj
    rcases (new_ _).mp hj with eq|prev
    · unfold First.parent at eq;omega
    have range := active _ prev
    change j=epoch.tree.fresh ∨ j=epoch.tree.fresh+2 at range
    omega
  · rw [eq]
    change post.potential fleet epoch≤_
    change post.potential fleet epoch=g.potential n epoch at cost
    have cost1 : 147+d.potential f epoch≤c.potential m epoch+147 := one.cost
    have cost2 : 147+g.potential n epoch≤d.potential f epoch+147 := two.cost
    omega

theorem first_runs {rs} (s : PairPage.Mem) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket (rep::rs)) (lo : s.reg 1=.ptr i) (hi : s.reg 15=.ptr j)
    (lower : SideAt fb c.tag q i (.key (Key.named c.tag rep.lo)))
    (upper : SideAt fb c.tag q j (.key (Key.named c.tag rep.hi))) :
    ∃t post b a,First.program.Runs s t 41425 (s.size+86) ∧ t.reg 0=post.root ∧
      Ready post b t.heap (Stream.inserted post epoch [rep]) fb q (initialRoot epoch rep) a (t.reg 1) ∧
      Continuation c post q q fb ∧ (∀j,post.active j → j<epoch.tree.fresh+3) ∧
      post.potential b (Stream.inserted post epoch [rep])≤c.potential m epoch ∧
      Preserves s.heap t.heap := by
  obtain ⟨t,post,b,a,run,ptr,full,other⟩ := first_masked (A:=∅) s old empty blank logical lo hi
    lower upper (fun _ _ rd => rd) (Finset.empty_subset _) (by simp)
  rw [mask_empty] at full
  exact ⟨t,post,b,a,run,ptr,full,other⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
