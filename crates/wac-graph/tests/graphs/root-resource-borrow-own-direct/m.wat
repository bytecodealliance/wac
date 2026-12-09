(component
  (import "item" (type $item (sub resource)))
  (import "loan" (func (param "value" (borrow $item))))
  (import "consume" (func (param "value" (own $item))))
)
