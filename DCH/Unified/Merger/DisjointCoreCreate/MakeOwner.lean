module
public import DCH.Unified.Merger.DisjointCoreCreate.Assign
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split rightRead)
namespace Bridge

def makeOwner (side : Bool) : Routine 35 10 := .seq 9 bothBounds (attach side)

structure Added (old new_ : Heap) (next_ : Option ℕ) (z : SiteData) (o : OwnerRec)
    (u v : Loc) : Prop where
  rows : ∃ g h, let k := h ∪ (g ∪ old)
    Descriptor z.lo o.leftSrc v o.rightSrc g ∧ Descriptor z.hi o.rightSrc o.leftSrc u h ∧
    g.Disjoint old ∧ h.Disjoint (g ∪ old) ∧ z.addr ∉ k ∧ o.addr ≠ z.addr ∧ o.addr ∉ k ∧
    Split new_ (single o.addr (ownerRow o z.addr))
      ((updField k next_ 0 (.ptr z.addr)).insert z.addr (siteRow z .nil (optPtr next_)))
  closed : z.closed = true ∧ z.inner = [] ∧ z.keys = [] ∧ z.handle = .nil ∧
    z.storage = ∅ ∧ z.splitterPhi = 0

variable {s : Wide} {p q a u v b : Loc} {x : Data} {next_ : Option ℕ}

theorem makeOwner_runs (partner : Partner x p q a u v b) (data : Nodes s p q a b)
    (head : SiteHead s.heap (optPtr next_)) (cur : s.reg 22 = optPtr next_)
    (U : s.reg 19 = .ptr u.addr) (V : s.reg 20 = .ptr v.addr)
    (ca : cacheLink s.heap a) (cu : cacheLink s.heap u) (cv : cacheLink s.heap v)
    (cb : cacheLink s.heap b) :
    ∃ t, ∃ z : SiteData, ∃ j, let o : OwnerRec := ⟨j,p,q,a,b⟩
      (makeOwner p.side).Runs s t 128 (s.size+6) ∧ t.reg 0 = .ptr z.addr ∧
      OwnerAt x z o ∧ Added s.heap t.heap next_ z o u v := by
  obtain ⟨w,lo,hi,g,h,go,split,sep,d,e,L,H,keep⟩ :=
    bothBounds_runs data.rega U V data.regb ca cu cv cb
  have rd {i r} (lk : s.heap.lookup i = some r) : w.heap.lookup i = some r := by
    rw [split.eq];exact rightRead split.sep (rightRead sep lk)
  have move {z} (link : nodeLink s.heap z) : nodeLink w.heap z := by
    obtain ⟨r,lk,ptr⟩ := link
    exact ⟨r,rd lk,ptr⟩
  have nodes : Nodes w p q a b := ⟨(keep 0 (by decide)).trans data.regp,
    (keep 1 (by decide)).trans data.regq,(keep 2 (by decide)).trans data.rega,
    (keep 5 (by decide)).trans data.regb,move data.lp,move data.lq,move data.la,move data.lb⟩
  have old : SiteHead w.heap (optPtr next_) := by
    generalize optPtr next_ = ptr at *
    cases head with
    | nil => exact .nil
    | cons lk => exact .cons (rd lk)
  obtain ⟨t,i,j,call,fr,ne,nj,ptr,out⟩ :=
    attach_runs p.side nodes old ((keep 6 (by decide)).trans cur) L H
  rw [split.eq] at fr nj out
  have sz := go.output_size
  let o : OwnerRec := ⟨j,p,q,a,b⟩
  refine ⟨t,paired lo hi p.side i o,j,(Routine.seq_runs 9 go call).mono le_rfl (by omega),
    ptr,⟨rfl,rfl,rfl,?_⟩,⟨g,h,d,e,sep,split.sep,fr,ne,nj,out⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨l,ll,lv,lb,_⟩ := d.line
  obtain ⟨r,rr,ra,ru,_⟩ := e.line
  exact ⟨l,r,ll,rr,d.kind,e.kind,d.vertex,e.vertex,lb,ra,by
    change Partner x p q a r.b l.a b
    rw [ru,lv];exact partner⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
