module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

open SplitterFast (K_step)
variable {s t : ArchivePath.State} {z : SiteData} {a h f : Heap} {vs opposite : List Loc}
  {right side : Bool} {w : Word}

def growPacket (right side : Bool) : Routine 124 10 :=
  .seq 8 (.seq 8 (fetchTree.toRoutine 8) resumeTree)
    (.seq 8 (insertPacket right) ((directFinish side).toRoutine 8))

structure ExtendedSite (s t : ArchivePath.State) (z : SiteData) (h f : Heap) (w : Word)
    (vs opposite : List Loc) (right side : Bool) (work : ℕ) : Prop where
  next : t.reg 4 = w
  result : ∃ root n a g l u head tail west east m,
    let y := extended z side right vs root n a
    Rep y.handle l u y.entries n a ∧ y.splitterPhi = fastSplitter.openPhi y.entries n ∧
    Split t.heap g (a ∪ f) ∧ a.Disjoint f ∧ g.keys = h.keys ∧
    At g y l u w head tail west east ∧ Cursor.Slice opposite head tail west east ∧
    (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧ m ≤ 4*z.entries.length+4 ∧
    work + siteReserve y ≤ siteReserve z + C_win_res*(1+vs.length) + rate_sp*(K_step*m) ∧
    ∃ i, z.handle = .ptr i ∧ i ∈ s.heap ∧ (i ∈ t.heap → i ∈ a)

/-- Release the old suspension header before insertion. If the allocator
reuses its address, the new tree owns that row. -/
theorem growPacket_runs (input : ResumeInput s z h f w opposite)
    (wrap : Suspended z false) (len : z.keys.length = z.inner.length)
    (path : Trail (h ∪ f) right (s.reg 38) (s.reg 37) vs)
    (ord : ((attach right (vs.map rawEntry) z.entries).map Prod.fst).Pairwise (· < ·))
    (side : Bool) :
    ∃ t work, (growPacket right side).Runs s t work
        (max s.size ((h ∪ f).keys.card+2*(z.entries.length+vs.length)+1)) ∧
      ExtendedSite s t z h f w vs opposite right side work := by
  obtain ⟨p,q,rd⟩ := input.row
  obtain ⟨u,a,run,rel⟩ := resumeTree_runs (s:=s.put 0 z.handle) wrap input.split rfl
  obtain ⟨n,m,tree,bound,phi⟩ := rel.single
  have keep (i : Fin 124) (le : 32 ≤ i.val) : u.reg i = s.reg i := by
    rw [rel.keep i le];simp [Store.put,show i ≠ 0 by omega]
  obtain ⟨y,k,c,work,go,sp,rep,fee,_,save⟩ := insertPacket_runs path tree rel.split
    (keep 37 (by decide)) (keep 38 (by decide)) ord
  have same (i : Fin 124) (lo : 32 ≤ i.val) (hi : i.val < 37) : y.reg i = s.reg i :=
    (save i lo (by omega)).trans (keep _ lo)
  obtain ⟨site,dis⟩ := sp.swap input.dis
  obtain ⟨t,g,ev,part,sz,installed,away,next⟩ := directFinish_exec
    ((same 32 (by decide) (by decide)).trans input.current) site rd input.unique side
    (attach right vs z.inner) (attach right (vs.map fun v => v.point.pt.1) z.keys) k c
  have finish : ((directFinish side).toRoutine 8).Runs y t 33 y.size := (Step.sound _ _ ev).1
  rw [same 33 (by decide) (by decide),same 34 (by decide) (by decide),
    same 35 (by decide) (by decide),same 36 (by decide) (by decide)] at installed
  have total := Routine.seq_runs 8 (Routine.seq_runs 8 input.fetch run) (Routine.seq_runs 8 go finish)
  rw [phi] at fee
  refine ⟨t,_,total.mono le_rfl ?_,next,y.reg 0,k,c,g,y.reg 24,y.reg 25,_,_,_,_,m,?_,rfl,
    part,dis,sz,installed,input.slice,away,bound,packet_credit len fee,?_⟩
  · have sub := run.output_size
    change u.size ≤ s.size at sub
    have more := go.output_size
    change max (max s.size s.size) _ ≤ _
    omega
  · rw [extended_entries len];exact rep
  obtain ⟨i,addr,off,_⟩ := rel.freed
  have miss := (rel.split.fresh off).2
  rw [Finmap.mem_union,not_or] at miss
  refine ⟨i,addr,?_,?_⟩
  · obtain ⟨_,_,⟨j,e,_,storage⟩,_⟩ := wrap.choose_spec
    obtain rfl := Word.ptr.inj (addr.symm.trans e)
    rw [input.split.eq,storage,Finmap.mem_union]
    exact .inl (Finmap.mem_insert.mpr (.inl rfl))
  rw [part.eq,Finmap.mem_union,Finmap.mem_union]
  exact fun hit => (hit.resolve_left (fun a => miss.1
    (Finmap.mem_keys.mp (sz ▸ Finmap.mem_keys.mpr a)))).resolve_right miss.2

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
