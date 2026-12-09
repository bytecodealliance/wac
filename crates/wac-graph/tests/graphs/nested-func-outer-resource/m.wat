(component
  (import "left" (instance $left (export "item" (type (sub resource)))))
  (import "right" (instance $right (export "item" (type (sub resource)))))
  (alias export $left "item" (type $left-item))
  (alias export $right "item" (type $right-item))
  (import "factory" (instance
    (export "make-left" (func (result (own $left-item))))
    (export "make-right" (func (result (own $right-item))))
    (export "inspect" (func (param "left" (borrow $left-item)) (param "right" (borrow $right-item))))))
)
