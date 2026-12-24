module

public import DCH.Merger.Machine.BridgeFiniteBinding

/-! Bind the new facing shells and either ordering of the equality's
partner fields after locating a surviving public edge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Retarget
open PointerMachine FingerTree.Code SourceSplice Overlay Capture CrossingRoute
open scoped Classical

def relink (back : Bool) : Routine R F := .seq 5 (renewSlots.code 5) ((label back).code 5)
def relinkCost (back : Bool) := renewSlots.cost+1+(label back).cost

theorem relink_run {xs : Bool→List Cell} {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) (dis : exclusive (I.replace d p L)) (s : Mem) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (old : OldContacts I s.heap loc room p) (z : Tagged) (e : Point×Point) (g : Bool) (a b : Cell) (rev : Bool)
    (ass : Assigned (I.replace d p L) z e) (inactive : ¬activeTag pre.getLast? post.head? z)
    (ls : e.1∈((I.replace d p L).side g).toFinset) (rt : e.2∈((I.replace d p L).side (!g)).toFinset)
    (event : BridgeEvent ((I.replace d p L).side g).toFinset ((I.replace d p L).side (!g)).toFinset e.1 e.2 a.point b.point)
    (pl : s.reg 34=.ptr (loc e.1)) (pr : s.reg 35=.ptr (loc e.2)) (pa : s.reg 0=.ptr a.addr) (pb : s.reg 1=.ptr b.addr)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u b,room u b≠i) :
    ∃ t,(relink rev).Runs s t (relinkCost rev) s.size ∧ CrossingRoute.Updated (I.replace d p L) s.heap t.heap loc room i z e g a b false rev xs := by
  let J := I.replace d p L
  obtain ⟨edge,mixed⟩ := outside_edge legal gone cut dis ass inactive
  have lp : e.1≠p := fun h => gone ((congrArg (fun u => u∈J.points) h).mp (upperVertices_subset _ ass.1.1))
  have rp : e.2≠p := fun h => gone ((congrArg (fun u => u∈J.points) h).mp (upperVertices_subset _ ass.1.2.1))
  obtain ⟨x,y,px,py,sl,sr,apart,cx,cy⟩ := old.find _ _ edge mixed lp rp
  obtain ⟨u,set_,write,out,inc,regs⟩ := renew_slots s a b x y loc room (px ▸ pl) (py ▸ pr) pa pb
    (px ▸ sl) (py ▸ sr) (px ▸ py ▸ apart) (px ▸ cx) (py ▸ cy)
  have keys : u.heap.keys=s.heap.keys := by rw [write,Data.reface_keys,Data.reface_keys]
  obtain ⟨patch,partners,frame⟩ := label_exec u i rev (.ptr (loc e.1)) (.ptr (loc e.2)) ((regs 37 (by decide) (by decide)).trans eventRow)
    (keys ▸ live) ((regs 34 (by decide) (by decide)).trans pl) ((regs 35 (by decide) (by decide)).trans pr)
  let k := labelHeap u.heap i rev (.ptr (loc e.1)) (.ptr (loc e.2))
  have run := Routine.seq_runs 5 (Script.sound _ 5 set_).1 (Script.sound _ 5 patch).1
  have sz : u.size=s.size := congrArg Finset.card keys
  rw [px,py] at write
  rw [px] at out
  rw [py] at inc
  have adj := (side_union J g).symm ▸ ass.1
  refine ⟨{u with heap:=k},run.mono le_rfl (by simp [sz]),⟨⟨e.1,e.2,ass.1,ass.2.2,ass.2.1,partners⟩,⟨x,y,px,py,?_,?_,?_,?_,?_⟩,by simp [private_]⟩⟩
  · exact ⟨py ▸ rt,py ▸ adj,py ▸ event⟩
  · exact ⟨px ▸ ls,px ▸ adj,px ▸ event⟩
  · exact ⟨(frame _ 0 (.inl (private_ _ _))).trans out.edit,(frame _ 1 (.inl (private_ _ _))).trans out.keep,
      (frame _ 2 (.inl (private_ _ _))).trans out.target⟩
  · exact ⟨(frame _ 0 (.inl (private_ _ _))).trans inc.edit,(frame _ 1 (.inl (private_ _ _))).trans inc.keep,
      (frame _ 2 (.inl (private_ _ _))).trans inc.target⟩
  · exact congrArg (fun h => labelHeap h i rev (.ptr (loc e.1)) (.ptr (loc e.2))) write

end DCH.Merger.Physical.BridgeCode.Retarget
