module

public import DCH.JoinDelete.ExtractorOwnership
public import DCH.JoinDelete.ExtractorFollowing
import Mathlib.Tactic

/-! Preserve the caller rows on both heaps, including the one where the reported cells have been transferred to their consumer. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {k : Storage} {i : ℕ}

def External (h : Storage) (dir : ℕ) (I : Inputs) (i : ℕ) : Prop :=
  ∀reg l r A B es,Ready ⟨reg,h⟩ I dir l r A B es → i∉owned dir l r A B es

def Kept (h k : Storage) (dir : ℕ) (I : Inputs) : Prop :=
  ∀i∈h.keys,External h dir I i → k.lookup i=h.lookup i

theorem external_of_ready {reg} (a : Ready ⟨reg,h⟩ I dir l r A B es)
    (out : i∉owned dir l r A B es) : External h dir I i := by
  intro reg' l' r' C E entries b hi
  have left_ := Word.ptr.inj (Option.some.inj (a.roots.leftHeader.symm.trans b.roots.leftHeader))
  have right_ := Word.ptr.inj (Option.some.inj (a.roots.rightHeader.symm.trans b.roots.rightHeader))
  subst l' r'
  have eq := thread_determined a.roots.leftSource b.roots.leftSource
  have eq' := thread_determined a.roots.rightSource b.roots.rightSource
  subst C E
  apply out
  rcases List.mem_append.mp hi with src|handle
  · exact List.mem_append_left _ src
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handle
  obtain ⟨⟨_,valid⟩,back,_⟩ := b.refs e he
  obtain ⟨g,v,own,_⟩ := valid.owned
  have hv : v∈if g then B else A := by rw [←b.side];exact List.mem_filterMap.mpr ⟨e,he,own⟩
  obtain ⟨f,hf,other,_⟩ := a.members hv
  exact List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,
    Word.ptr.inj (Option.some.inj (((a.refs f hf).2.1 g v other).symm.trans (back g v own)))⟩)


theorem external_post (before : Stored D dir l r A B I start u.heap)
    (done_ : Compact.Result D u t dir l r A B es I d p L start g)
    (live : i∈u.heap.keys) (free : External u.heap dir I i) :
    External t.heap dir after_ i := by
  obtain ⟨C,E,after,_,private_⟩ := done_.resident
  obtain ⟨reg,fs,post,align⟩ := after.1.expose
  obtain ⟨_,old,ready,names⟩ := before.1.expose
  apply external_of_ready post
  intro bad
  apply free _ _ _ _ _ _ ready
  rcases List.mem_append.mp bad with src|handles
  · apply List.mem_append_left
    exact List.mem_append.mpr ((List.mem_append.mp src).imp id fun miss => private_.1 i miss live)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
  obtain ⟨⟨_,valid⟩,_⟩ := post.refs e he
  obtain ⟨b,x,hx,_⟩ := valid.owned
  have atSide : x∈if b then E else C := by rw [←post.side];exact List.mem_filterMap.mpr ⟨e,he,hx⟩
  have mem : e.group.primary.point∈(C++E).map Cell.point := List.mem_map.mpr
    ⟨x,by cases b <;> simp at atSide <;> simp [atSide],(valid.rows b x hx).1⟩
  have hp : e.group.primary.point∈(after_).points := by
    rw [List.map_append,post.left,post.right] at mem
    simpa [Inputs.points] using mem
  have row := (align _ mem).symm.trans (SharedHandle.Alignment.locate_mem post.points he)
  obtain ⟨z,hz,eq⟩ := private_.2 _ hp (row.symm ▸ live)
  have prev := points_of_ready ready hz
  obtain ⟨f,hf,_,addr⟩ := ready.item prev
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨f,hf,addr.trans ((names _ prev).trans (eq.symm.trans row))⟩)

def Protected (u t : Local) (dir : ℕ) (I J : Inputs) : Prop :=
  Kept u.heap t.heap dir I ∧
  (∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs →
    ∀i∈u.heap.keys,External u.heap dir I i → i∉xs.map Cell.addr) ∧
  ∀i∈u.heap.keys,External u.heap dir I i → External t.heap dir J i

theorem protect {reg} (before : Stored D dir l r A B I start u.heap) (ready : Ready ⟨reg,u.heap⟩ I dir l r A B es)
    (done_ : Compact.Result D u t dir l r A B es I d p L start g)
    (owned_ : OutputOwned u t dir l r A B es) : Protected u t dir I after_ := by
  refine ⟨fun i live out => done_.frame _ live (out _ _ _ _ _ _ ready),?_,fun _ => external_post before done_⟩
  intro xs hd ch i live out hit
  exact (owned_ xs hd ch i hit).elim (fun bad => bad live) (out _ _ _ _ _ _ ready)

theorem handoff {next : LocatorTable} {a : CallResult Cache} {alg}
    (done_ : Response alg D dir u t s I loc d p L a next) (guard : Protected u t dir I after_) :
    Transfer D t.heap (news_) (t.reg 0) next
      (fun k => Paired D dir k a.state (after_) next ∧ Kept u.heap k dir I) := by
  obtain ⟨h,xs,⟨ok,l,r,A,B,cache⟩,ext,hd,ch,pts,bases,fresh⟩ := done_.packet.contents
  let cut := xs.map Cell.addr
  let k := Reclaim.erased t.heap cut
  have keep (i) (no : i∉cut) : k.lookup i=t.heap.lookup i := by
    simp [k,Reclaim.erased,MergerOutput.erased_lookup,no]
  have inner : Extends h k := by
    intro i row read_
    rw [keep _ (fun mem => fresh i mem (Finmap.mem_of_lookup_eq_some read_))];exact ext _ _ read_
  have outer : Extends k t.heap := by
    intro i row read_
    have visible : i∈k.keys := Finmap.mem_of_lookup_eq_some read_
    rw [show k.keys=t.heap.keys \ cut.toFinset from Reclaim.erase_keys ..] at visible
    rw [←keep _ (fun hit => (Finset.mem_sdiff.mp visible).2 (List.mem_toFinset.mpr hit))]
    exact read_
  refine ⟨k,xs,⟨⟨ok,l,r,A,B,Init.Stored_copy cache inner⟩,?_⟩,outer,hd,ch,pts,bases,?_⟩
  · intro i live free
    exact (keep _ (guard.2.1 _ hd ch i live free)).trans (guard.1 _ live free)
  · intro i hit
    simp [k,Reclaim.erase_keys,cut,hit]

theorem mixed_protected (ok : layout s I loc) (before : Stored D dir l r A B I loc.locate u.heap)
    (arg : u.reg 0=.ptr (loc.locate p)) (root : u.reg 9=.ptr dir)
    (packet : Packet D u.heap L (u.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive after_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (first : Handle.firstPass I≤s.reserve) :
    ∃t ans next,Response Zig.algorithm D dir u t s I loc d p L ans next ∧ Protected u t dir I after_ := by
  obtain ⟨skipped,t,es,g,path,run,⟨reg,ready⟩,out,owned_⟩ := Zig.runs_reserved before arg root packet legal away dis private_
  have limit := path.limit
  have splice := count_splice p L (I.side d)
  suffices paid : 457+37*L.length+351*(news_).length+300*skipped.length≤s.reserve+editFee L.length (news_).length from by
    obtain ⟨a,n,e⟩ := response (alg:=Zig.algorithm) ok legal run out paid
    exact ⟨t,a,n,e,protect before ready out owned_⟩
  unfold Handle.firstPass at first
  unfold editFee
  cases d <;> simp only [Inputs.replace,Inputs.write,Inputs.side,Bool.false_eq_true,↓reduceIte] at limit splice ⊢ <;> omega


end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
