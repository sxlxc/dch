module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ScrubGuards
import Mathlib.Tactic

/-! Construct the six renewal banks from cut and locator fingers. The
three optional scans use a nil head and limit when a band is empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open scoped Classical
open RenewPrep BackChain
variable {s t : Mem} {h f g : Heap} {cs kept : List Cut} {e : Slab.Hook}
  {pre post : Option ℕ} {vs : List Loc} {w : Renew.Window} {j : Fin 10} {high : Bool}

namespace Retiring

theorem Slice.pointer (a : Slice h post pre cs) (i : ℕ) (m : i ∈ cs.map Cut.addr) :
    ∃ r k, h.lookup i = some r ∧ r 0 = .ptr k := by
  induction cs generalizing pre with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨r,lk,fields⟩ := a.1
      exact ⟨r,c.left.cache,eq.symm ▸ lk,congrFun fields 0⟩
    exact ih a.2.2 m

theorem Slice.transfer (a : Slice h post pre cs) (defs : Cuts.Definitions h cs)
    (same : ∀ i ∉ cs.map Cut.addr, g.lookup i = h.lookup i) : Cuts.Definitions g cs := by
  have keep {i : ℕ} {p : PerturbCmp.TaggedPoint} (rd : h.lookup i = some (cutPointRow p)) :
      g.lookup i = some (cutPointRow p) := by
    refine (same _ ?_).trans rd
    intro m
    obtain ⟨_,_,lk,key⟩ := a.pointer i m
    cases Option.some.inj (lk.symm.trans rd)
    contradiction
  exact fun c m => ⟨keep (defs _ m).1,keep (defs _ m).2⟩

structure Fences (j : Fin 10) (f : Heap) (e : Slab.Hook) (cs : List Cut) : Prop where
  entry : cutEntry j f e cs
  root : e.root ∈ f.keys
  post : Live f e.post
  back : cs = [] → ∀ i, e.post = some i → ∃ row, f.lookup i = some row ∧ row 7 = optPtr e.pre

theorem Fences.live_pre (a : Fences j f e cs) : Live f e.pre := by
  intro i hit
  have rd := a.entry
  simp only [cutEntry,hit] at rd
  obtain ⟨_,lk,_⟩ := rd
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)

structure Sources where
  markers : Word
  endMarkers : Word
  guards : Word
  endGuards : Word
  gaps : Word

structure Scans (d : Sources) (high : Bool) (f : Heap) (w : Renew.Window)
    (kept : List Cut) : Prop where
  markers : ∃ ps, RenewPrep.Chain f (markerFields high f) 1 d.endMarkers d.markers ps ∧
    Points f ps w.markers
  guards : ∃ ps, RenewPrep.Chain f guardRecord 1 d.endGuards d.guards ps ∧
    Guards f ps.reverse w.guards ∧ ps.reverse.map (· 0) = kept.map (Word.ptr ∘ Cut.addr)
  gaps : Gaps.Bands f d.gaps w.gaps

def empty : Sources := ⟨.nil,.nil,.nil,.nil,.nil⟩

theorem bare (high : Bool) (f : Heap) (xs : List PerturbCmp.TaggedPoint) :
    Scans empty high f ⟨[],[],xs,[]⟩ [] :=
  ⟨⟨[],.done,.nil⟩,⟨[],.done,.nil,rfl⟩,.nil⟩

def endReg (a b : Word) : Fin 16 → Word :=
  ![a,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,b,.nil,.nil,.nil,.nil,.nil]

def cutReg (e : Slab.Hook) (cs : List Cut) : Fin 16 → Word :=
  ![cutStart cs e.post,.nil,.nil,.nil,cutStart cs e.post,optPtr e.pre,.nil,.nil,.nil,
    .ptr e.root,optPtr e.post,.nil,.nil,.nil,.nil,.nil]

def trimReg (vs : List Loc) : Fin 16 → Word :=
  ![.nil,.nil,.nil,.nil,.nil,.nil,InitLane.first vs,.nil,.nil,.nil,.nil,
    optPtr (laneTail vs),.nil,.nil,.nil,.nil]

def Sources.work (d : Sources) (e : Slab.Hook) (cs : List Cut) (vs : List Loc) (f : Heap) :=
  workStore (cutReg e cs) (trimReg vs) (endReg (head vs .nil) .nil)
    (endReg d.markers d.endMarkers) (endReg d.guards d.endGuards) (endReg d.gaps .nil) f

structure LaneData (f : Heap) (vs : List Loc) (cs : List Cut) (w : Renew.Window) (after_ : Word) :
    Prop where
  next : SavedNext f (laneTail vs) after_
  lane : RenewPrep.Lane (trimmed f vs) .nil vs
  points : w.vertices = vs.map Loc.point
  simple : (vs.map Loc.point).Nodup
  caches : (vs.map Loc.cache).Nodup
  fresh : (w.result.2.flatMap Cuts.ends).Sublist (vs.map Loc.point)
  pool : ∃ U, w.InPool U
  marks : Slab.MarksReady (trimmed f vs) (cs.map Cut.addr) vs w.result.2

variable {d : Sources} {a : Word}

theorem LaneData.last (data : LaneData f vs cs w a) : Live f (laneTail vs) := by
  intro i e
  have next_ := data.next
  simp only [SavedNext,e] at next_
  obtain ⟨_,lk,_⟩ := next_
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)

theorem prepare (cut : Slice h e.post e.pre cs) (split : Split s.heap h f)
    (inv : Inventory h (cs.flatMap Cut.ids)) (defs : Cuts.Definitions h cs)
    (fence : Fences j f e cs) (data : LaneData f vs cs w a)
    (feeds : Scans d high (trimmed f vs) w kept)
    (cur : s.reg 0 = cutStart cs e.post) (stop : s.reg 10 = optPtr e.post)
    (nil : s.reg 8 = .nil) :
    ∃ (t : Mem) (p : Preparation j high t), walk.Runs s t (7*cs.length+1) s.size ∧
      t.heap.keys = s.heap.keys ∧ (∀ i : Fin 16, i ≠ 0 → t.reg i = s.reg i) ∧
      p.work = d.work e cs vs t.heap ∧ p.cs = cs ∧ p.kept = kept ∧ p.vs = vs ∧
      p.hook = e ∧ p.w = w ∧ p.base = f ∧ p.after_ = a := by
  have nd := (Cut.addr_sub cs).nodup inv.simple
  obtain ⟨t,g,go,part,keys,rows,same,fix,_⟩ := walk_runs cut split nd cur stop nil
  have size : t.heap.keys = s.heap.keys := by
    rw [part.eq,split.eq,Finmap.keys_union,Finmap.keys_union,keys]
  let stage : Preparation j high t :=
    ⟨⟨cutReg e cs,t.heap⟩,⟨trimReg vs,t.heap⟩,⟨endReg (head vs .nil) .nil,t.heap⟩,
     ⟨endReg d.markers d.endMarkers,t.heap⟩,⟨endReg d.guards d.endGuards,t.heap⟩,
     ⟨endReg d.gaps .nil,t.heap⟩,g,f,vs,w,cs,kept,e,a,
     ⟨part,inv.same keys,nd,rows,cut.transfer defs same,fence.entry,rfl,
      ⟨rfl,fence.back,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,data.next,
      ⟨data.lane,rfl,data.points,feeds.markers,feeds.guards,feeds.gaps⟩,rfl,data.simple,
      data.caches,data.fresh,fence.root,fence.live_pre,fence.post,data.last,data.pool,data.marks⟩⟩
  exact ⟨t,stage,go,size,fix,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
