module

public import DCH.Unified.Merger.MergerBands.Cache
public import DCH.Unified.Merger.MergerBands.Update
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

theorem Banks.put_left {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10)
    (dst : Fin m) (w : Word) :
    (Banks.store a b h).put (Fin.castAdd n dst) w =
      Banks.store (Function.update a dst w) b h := by
  suffices ((Banks.store a b h).put (Fin.castAdd n dst) w).reg =
      (Banks.store (Function.update a dst w) b h).reg from congrArg (fun r => Store.mk r h) this
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · by_cases e : l = dst
    · subst l; simp [Store.put]
    simp [Store.put,e,show Fin.castAdd n l ≠ Fin.castAdd n dst from
      fun eq => e (Fin.castAdd_inj.mp eq)]
  have ne : Fin.natAdd m r ≠ Fin.castAdd n dst := by
    intro e
    have he := congrArg Fin.val e
    change m+r.val = dst.val at he
    omega
  simp only [Store.put,Function.update_of_ne ne]
  exact (Banks.right_reg ..).trans (Banks.right_reg ..).symm

namespace Update
open SymbolicApply
open SymbolicBridgeSearch (SearchRegs)

abbrev Ports := BanksCount + 16
def headPort : Fin Ports := Fin.castAdd 16 (Fin.castAdd Renew.Regs
  (Fin.castAdd SearchRegs applyPatchHeadReg))

def packed (a : Fin ApplyRegs → Word) (b : Fin SearchRegs → Word)
    (v m c : Renew.Port) (d : Fin SymbolicCreate.CreateRegs → Word)
    (report : Renew.Port) (h : Rows 10) : Store Ports 10 :=
  Banks.store (file a b v m c d h).reg report h

theorem setHead (a : Fin ApplyRegs → Word) (b : Fin SearchRegs → Word)
    (v m c : Renew.Port) (d : Fin SymbolicCreate.CreateRegs → Word)
    (report : Renew.Port) (h : Rows 10) (w : Word) :
    (packed a b v m c d report h).put headPort w =
      packed (Function.update a applyPatchHeadReg w) b v m c d report h := by
  unfold packed file headPort
  rw [Banks.put_left]
  have mid := congrArg Store.reg (Banks.put_left (Banks.store a b h).reg
    (Renew.args v m c d h).reg h (Fin.castAdd SearchRegs applyPatchHeadReg) w)
  have inner := congrArg Store.reg (Banks.put_left a b h applyPatchHeadReg w)
  change Function.update (Banks.store a b h).reg (Fin.castAdd SearchRegs applyPatchHeadReg) w =
    (Banks.store (Function.update a applyPatchHeadReg w) b h).reg at inner
  rw [inner] at mid
  exact congrArg (fun f => Banks.store f report h) mid

def prepared (a : Fin ApplyRegs → Word) (u : Mem) : Store ApplyRegs 10 :=
  (⟨a,u.heap⟩ : Store ApplyRegs 10).put applyPatchHeadReg (u.reg 0)

structure Loaded (side : Bool) (l r : Option TaggedPoint) (L : List Point) (pool : Finset Point)
    (s u : Mem) (a : Fin ApplyRegs → Word) (cache : Cache) (xs : List Patch.Entry) : Prop where
  run : (Patch.splice side).Runs s u (32*xs.length+53) (s.size+xs.length)
  rows : ∃ g, u.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys.card = xs.length ∧
    Patch.Chain g (u.reg 0) xs
  order : xs.map Prod.snd = Patch.window side l r L
  bound : xs.length ≤ L.length+2
  edit : (cache.edit xs).Ready pool (prepared a u)

theorem load {side : Bool} {l r : Option TaggedPoint} {L : List Point} {pool : Finset Point}
    {s : Mem} {a : Fin ApplyRegs → Word} {cache : Cache} {dir : Directory} {ads : List ℕ}
    (base : DirStored10 dir s.heap pool) (sub : ∀ p ∈ L, p ∈ pool)
    (pkt : Packet10 dir s.heap (s.reg 0) L ads) (left : Patch.Anchor s.heap (s.reg 10) l)
    (right : Patch.Anchor s.heap (s.reg 11) r)
    (ends : ∀ x ∈ l.toList ++ r.toList, x ∈ activePool pool)
    (cached : cache.Stored pool ⟨a,s.heap⟩ (Patch.window side l r L).length) :
    ∃ u xs, Loaded side l r L pool s u a cache xs := by
  obtain ⟨u,g,xs,run,heap,sep,chain,order,card,_⟩ := Patch.splice_runs side base sub pkt left right
  have len : xs.length = (Patch.window side l r L).length := by
    simpa using congrArg List.length order
  rw [← len] at run card cached
  refine ⟨u,xs,run,⟨g,heap,sep,card,chain⟩,order,len.le.trans (Patch.window_length ..),
    cached.ready ?_ chain heap sep⟩
  intro x m
  have mem : x.2 ∈ xs.map Prod.snd := List.mem_map_of_mem m
  rw [order,Patch.window,List.mem_append,List.mem_append] at mem
  rcases mem with (left|fresh)|right
  · exact ends _ (List.mem_append_left _ left)
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp fresh
    rw [← eq]
    cases side
    · exact mem_activePool_left (sub p hp)
    exact mem_activePool_right (sub p hp)
  exact ends _ (List.mem_append_right _ right)

end Update
end DCH.Unified.Merger.MergerBands
