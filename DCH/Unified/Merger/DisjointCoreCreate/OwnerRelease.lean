module
public import DCH.Unified.Merger.DisjointCoreCreate.OwnerHeap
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

open TieBookWrapper (Split)
namespace Bridge

def retire : Routine 35 10 := sites.code.bank 1

theorem retire_runs {s : Wide} {f g : Heap} (part : Split s.heap g f)
    (own : sites.owns (s.reg 0) g) :
    ∃ t, retire.Runs s t (sites.rate * (1 + g.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨t,go,heap⟩ := sites.sound (s.base (R:=34) (K:=1)) own part.eq part.sep
  have call := sites.code.bank_runs (s.extra (R:=34) (K:=1)) go
  rw [Store.extend_base] at call
  exact ⟨_,call,heap⟩

theorem Added.length {f g : Heap} {z : SiteData} {o : OwnerRec} {u v : Loc} {n}
    (a : Added f g n z o u v) (owner : z.owner = some o) : z.ids.length = 6 := by
  obtain ⟨_,_,lo,hi,_⟩ := a.rows
  obtain ⟨_,l,_⟩ := lo.line
  obtain ⟨_,r,_⟩ := hi.line
  obtain ⟨_,_,_,_,st,_⟩ := a.closed
  simp [SiteData.ids,owner,l,r,st]

theorem makeOwner_retire {s : Wide} {x : Data} {p q a u v b : Loc}
    (partner : Partner x p q a u v b) (data : Nodes s p q a b) (cur : s.reg 22 = .nil)
    (U : s.reg 19 = .ptr u.addr) (V : s.reg 20 = .ptr v.addr)
    (ca : cacheLink s.heap a) (cu : cacheLink s.heap u) (cv : cacheLink s.heap v)
    (cb : cacheLink s.heap b) :
    ∃ t, (Routine.seq 9 (makeOwner p.side) retire).Runs s t (129+sites.rate*7) (s.size+6) ∧
      t.heap = s.heap := by
  obtain ⟨y,z,j,go,ptr,ok,add⟩ :=
    makeOwner_runs (next_:=none) partner data .nil cur U V ca cu cv cb
  obtain ⟨g,part,own,inv⟩ := add.isolated ok.owner
  obtain ⟨t,run,hp⟩ := retire_runs (s:=y) part (by rw [ptr];exact own)
  rw [inv.count,add.length ok.owner] at run
  exact ⟨_,(Routine.seq_runs 9 go run).mono le_rfl (max_le le_rfl go.output_size),hp⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
