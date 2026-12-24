module
public import DCH.Unified.Merger.SpineFront.PackCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : Full} {D : Directory}

def slabAndPack := Routine.seq (main 19) (spineSlabRoutine.bank R_win) packAndCut
def packetWork (xs : List Point) := C_slab + 1 + packWork xs

/-- Non-demoting edits. The replacement is marked, indexed and ready to link.
The dead shortcut, if any, has already been unlinked and released. -/
theorem slabAndPack_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G false)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) false xs) :
    ∃ t mid y owned ext patch g data a lo hi rows l r vs,
      let gone := obsolete x b a lo hi false xs
      slabAndPack.Runs s t (packetWork xs) (C_spine * volume I + 4*xs.length + 1 + f.keys.card) ∧
      PostSlab root I J K G u b false p xs h f (low mid) owned ext x a lo hi rows l r ∧
      CutStep root x b gone (core y) (core t) owned ext g (patch ∪ f) ∧
      (∀ c ∈ gone, ∀ i ∈ c.ids, i ∉ t.heap) ∧
      Split t.heap owned ((patch ∪ g) ∪ f) ∧ (patch ∪ g).Disjoint f ∧
      patch.Disjoint ext ∧ PacketBases D vs ∧ PacketReady x a lo hi xs patch vs t ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      WindowQueue.Rows t.heap (rows.map Prod.snd) ∧
      (∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z) ∧
      t.size + 3 * gone.card = s.size + 4*xs.length ∧
      packetWork xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + packetWork xs ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨mid,owned,ext,a,lo,hi,rows,l,r,run,post,cand,_⟩ :=
    spineSlab_runs_at (s:=core s) at_ edit sp ptr top dir pkt
  let extra := s.extra (R:=140) (K:=R_win)
  have first := spineSlabRoutine.bank_runs extra run
  rw [show (core s).extend extra = s from Store.extend_base _] at first
  obtain ⟨t,y,patch,vs,g,data,go,step,out,sep,fresh,bases,ready,model,sv,hd,kept,sz⟩ :=
    post.pack (v:=mid.extend extra) (Store.base_extend ..) edit cand pkt
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [out.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  have same : mid.size = s.size := by
    change (low mid).heap.keys.card = s.heap.keys.card
    rw [post.split.size,rows_union_card post.disjoint,←Nat.add_assoc,
      ←rows_union_card (rows_disjoint_union_right.mp post.split.sep).1,post.domain,sp.size]
  refine ⟨t,mid,y,owned,ext,patch,g,data,a,lo,hi,rows,l,r,vs,
    (Routine.seq_runs (main 19) first go).mono le_rfl ?_,post,step,step.released,out,sep,fresh,bases,ready,
    model,sv,hd,kept,Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m)),
    fun z m => RetireQueue.move_closed (div.closed z m) fun i n => read _ (List.mem_flatMap.mpr
      ⟨_,m,n⟩),by rw [sz,same],?_,(post.decision edit).2⟩
  · have bound : s.size ≤ C_spine * volume I + f.keys.card := by
      rw [Store.size,sp.size];exact Nat.add_le_add_right at_.live_space _
    change max s.size (mid.size + _ + _) ≤ _
    omega
  rw [Nat.add_assoc,div.reserve,Nat.add_comm]

abbrev slabAndRetireCut := slabAndPack

theorem slabAndPack_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G false)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) false xs) :
    ∃ t mid y owned ext patch g x data a lo hi rows l r vs,
      let gone := obsolete x b a lo hi false xs
      slabAndPack.Runs s t (packetWork xs) (C_spine * volume I + 4*xs.length + 1 + f.keys.card) ∧
      PostSlab root I J K G u b false p xs h f (low mid) owned ext x a lo hi rows l r ∧
      CutStep root x b gone (core y) (core t) owned ext g (patch ∪ f) ∧
      (∀ c ∈ gone, ∀ i ∈ c.ids, i ∉ t.heap) ∧
      Split t.heap owned ((patch ∪ g) ∪ f) ∧ (patch ∪ g).Disjoint f ∧
      patch.Disjoint ext ∧ PacketReady x a lo hi xs patch vs t ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      WindowQueue.Rows t.heap (rows.map Prod.snd) ∧
      (∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z) ∧
      t.size + 3 * gone.card = s.size + 4*xs.length ∧
      packetWork xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + packetWork xs ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,mid,y,owned,ext,patch,g,rest⟩ := slabAndPack_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit sp ptr top dir pkt
  obtain ⟨data,a,lo,hi,rows,l,r,vs,run,post,step,gone,out,dis,fresh,_,more⟩ := rest
  exact ⟨t,mid,y,owned,ext,patch,g,x,data,a,lo,hi,rows,l,r,vs,run,post,step,gone,out,dis,fresh,more⟩

alias slabAndRetireCut_runs := slabAndPack_runs

end DCH.Unified.Merger.SpineFront
