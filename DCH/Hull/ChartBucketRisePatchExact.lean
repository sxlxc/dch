module

public import DCH.Hull.ChartBucketRisePatchRebuild
import Mathlib.Tactic

/-! The in-place fork instruction writes the exact addresses of its two children. In particular its numeric route cannot alias a sibling route on later edits. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}

variable {s t : Mem} {left_ : Bool} {ptr tail : Word} {C : Finset ℕ}
  {old : Item α} {fs : List (Page.Frame α)} {Q : Mem → Prop}
open PairPage (identical)
open HierarchySeekMachine (flagWord)



theorem resolve_exact (s : Mem)
    (at_ : Focus s.heap left_ ptr tail n d x y L.node R.node L.low R.high L.high R.low)
    (lhs : Binding addr slot fb tag s.heap l L) (rhs : Binding addr slot fb tag s.heap r R)
    (input : Input s (child left_ L.low R.low) (child left_ L.high R.high) ptr) :
    ∃t duration peak,resolve.Runs s t duration peak ∧
      t.heap=result s.heap l r d x y L.first R.last L.root R.root L.high R.low ∧ Input t L.low R.high tail := by
  obtain ⟨_,left⟩ := lhs.nav
  obtain ⟨_,right⟩ := rhs.nav
  obtain ⟨_,lh,_,ld⟩ := left.get.1
  obtain ⟨_,rh,_,rd⟩ := right.get.1
  obtain ⟨a,exec,same,next,lp,rp,head_,lower,upper,_⟩ :=
    pull_exec at_ ⟨_,lh,ld⟩ ⟨_,rh,rd⟩ input
  obtain ⟨m,ev,heap,lo,hi,lv,rv,num,den⟩ := compute_exec (a.base (K:=16)) L.first R.last L.root R.root
    L.last R.first (endpoint l.high) (endpoint r.low) lp rp (same ▸ lhs.desc)
    (same ▸ rhs.desc) (same ▸ lhs.upper) (same ▸ rhs.lower)
  let u := m.extend (a.extra (R:=16) (K:=16))
  have before : u.heap=s.heap := heap.trans same
  have high (j : Fin 32) (big : 16 ≤ j.val) : u.reg j=a.reg j := by
    have eq : Fin.natAdd 16 (⟨j.val-16,by omega⟩ : Fin 16)=j := Fin.ext (by simp;omega)
    rw [←eq]
    simp only [u,Store.extend,Fin.addCases_right,Store.extra]
  obtain ⟨t,update,res,pass⟩ := put_exec u (before.symm ▸ at_.site) l r
    ((high 16 (by decide)).trans head_) ((high 17 (by decide)).trans lower)
    ((high 18 (by decide)).trans upper) lo hi lv rv num den
  have first := (PageEditMachine.compute.code 0).bank_runs (a.extra (R:=16) (K:=16))
    (PageEditMachine.compute.sound 0 ev).1
  rw [Store.extend_base] at first
  have go := Routine.seq_runs 0 (pull.sound 0 exec).1 (Routine.seq_runs 0 first (put.sound 0 update).1)
  have saved (j : Fin 32) (hj : 16 ≤ j.val) : t.reg j=a.reg j := (pass j hj).trans (high _ hj)
  exact ⟨t,_,_,go,by rw [res,before],(saved _ (by decide)).trans next.low,
    (saved _ (by decide)).trans next.high,(saved _ (by decide)).trans next.cursor,(saved _ (by decide)).trans next.nil_⟩

theorem Changed.effect (c : Changed h k d x y) : Effect h k (branchArea n d x y) := by
  refine ⟨c.shape,?_⟩
  intro i no
  simp only [branchArea,touch,Finset.mem_insert,Finset.notMem_empty,or_false,not_or] at no
  exact c.frame _ no.2.1 no.2.2.1 no.2.2.2

theorem Foot.stay (lay : Foot addr src h l p A) (eff : Effect h k B) (apart_ : Disjoint A B) :
    Foot addr src k l p A :=
  lay.move (fun i hi => eff.frame i (Finset.disjoint_left.mp apart_ hi)) (fun _ _ _ _ hi => hi)

theorem Foot.result (left : Foot addr src h l L A) (right : Foot addr src h r R B)
    (site : Site h n d x y L.node R.node) (apart_ : Disjoint (branchArea n d x y) (A∪B))
    (off : Disjoint A B) :
    Foot addr src (Patch.result h l r d x y L.first R.last L.root R.root L.high R.low)
      (.link l r) (L.pair R n d y) (branchArea n d x y ∪ (A∪B)) := by
  let k := Patch.result h l r d x y L.first R.last L.root R.root L.high R.low
  have eff : Changed h k d x y := change site
  obtain ⟨dx,dy,xy⟩ := site.distinct
  have cut : k.lookup x=some (sepRow L.high R.low) := Finmap.lookup_insert _
  have desc : k.lookup d=some (descRow L.first R.last y) :=
    (Finmap.lookup_insert_of_ne _ dx).trans (Finmap.lookup_insert _)
  have root : k.lookup y=some (route l r L.root R.root) := by
    unfold k Patch.result
    rw [Finmap.lookup_insert_of_ne _ xy.symm,Finmap.lookup_insert_of_ne _ dy.symm,Finmap.lookup_insert]
  have nav := (eff.frame _ site.separate.1 site.separate.2.1 site.separate.2.2).trans site.nav
  obtain ⟨one,two⟩ := Finset.disjoint_union_right.mp apart_
  exact .fork (left.stay eff.effect one.symm) (right.stay eff.effect two.symm)
    ⟨nav,⟨_,_,desc⟩,⟨_,_,cut⟩,⟨_,root⟩,site.distinct,site.separate⟩ cut desc root apart_ off

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
